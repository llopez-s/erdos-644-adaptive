"""Mutate the exported sources in memory and exercise the axiom-report parser.

Run python -IB -X utf8 test_audit80.py -v beside audit80.py and lean_check.py.
The options --seven, --library and --exported have the same meaning as in audit80.py.
"""

import argparse
from pathlib import Path
import sys
import unittest

LOCAL = Path(__file__).resolve().parent
sys.path.insert(0, str(LOCAL))
import audit80 as audit

ROOT = LOCAL
LIBRARY = LOCAL.parent / "lean"
EXPORTED = None


def setUpModule():
    global check_report
    sys.path.insert(0, str(LIBRARY))
    from build import check_report


class SourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not __debug__:
            raise RuntimeError("Run without -O.")
        with audit.source_dir(ROOT, LIBRARY, EXPORTED) as source:
            cls.texts = {f.stem: f.read_text(encoding="utf-8") for f in source.glob("*.lean")}
        cls.st, cls.tr, cls.at, cls.cl, cls.ar, cls.pr = (
            cls.texts[name] for name in
            ("Statement", "Transfer", "Atoms", "Clauses", "Arithmetic", "Propagation")
        )
        path = ROOT / "certificate.txt"
        cls.cert = path.read_text(encoding="ascii").splitlines()
        _, env, trees, defs, req = audit.read_statement(cls.st, cls.tr)
        cls.info = (env, trees, defs, req)
        audit.check_links(cls.texts, req)
        rows, _, clauses = audit.check_clauses(cls.at, cls.cl, cls.tr, *cls.info)
        cls.rows, cls.clauses = rows, clauses

    def change(self, text, old, new):
        self.assertIn(old, text)
        return text.replace(old, new, 1)

    def test_links(self):
        for name, old, new in [
            ("Infeasible", "¬ Requirements p", "¬ Requirements p ∧ False"),
            ("Propagation", "  c1987 x h", "  c1986 x h"),
            ("Transfer", "h.req143", "h.req142"),
        ]:
            with self.subTest(change=new):
                texts = self.texts.copy()
                texts[name] = self.change(texts[name], old, new)
                with self.assertRaises(AssertionError):
                    audit.check_links(texts, self.info[-1])

    def test_requirements(self):
        for old, new in [
            ("req3 : 28 < p.y", "req3 : 28 ≤ p.y"),
            ("req3 : 28 < p.y", "req3 : 28 < p.y\n  req7 : 0 ≤ p.x"),
            ("req3 : 28 < p.y", "req3 : 28 < p.y\n  hidden : False"),
            ("36 - (93 - (2 * p.y))", "36 - (93 - (3 * p.y))"),
            ("req137 : ¬ aux174 p", "req137 : aux174 p"),
            ("req143 : p.GIJ <", "req143 : p.GIJ ≤"),
            ("req332 : 67 <", "req332 : 66 <"),
            ("(p.IGb + 108) <", "(p.IGb + 108) ≤"),
            ("req333 : p.IFJ <", "req333 : p.IFJ ≤"),
            ("(p.IFb + (((106 - p.y) - p.IFb) - (p.IFV + p.IFZ))) / 2", "(p.IFb + (((106 - p.y) - p.IFb) - (p.IFV + p.IFZ))) / 3"),
            ("req360 : 36 <", "req360 : 36 ≤"),
        ]:
            with self.subTest(change=new):
                st = self.change(self.st, old, new)
                with self.assertRaises((AssertionError, KeyError)):
                    audit.read_statement(st, self.tr)

    def test_encoding(self):
        for idx, old, new in [
            (0, "[(1,1), (2,-1)]", "[(1,1), (2,-2)]"),
            (1, "h3 : ¬ a3 x", "h3 : a3 x"),
            (2, "apply compareReal _ _ _ (1)", "apply compareReal _ _ _ (-1)"),
        ]:
            with self.subTest(change=new):
                sources = [self.at, self.cl, self.tr]
                sources[idx] = self.change(sources[idx], old, new)
                with self.assertRaises((AssertionError, KeyError)):
                    audit.check_clauses(*sources, *self.info)

    def test_certificate(self):
        for idx, old, new in [
            (0, "⟨negOne, false, 1⟩", "⟨negOne, false, 0⟩"),
            (0, "⟨r72, true, 0⟩", "⟨r72, true, 1⟩"),
            (1, "c2 x h u", "c3 x h u"),
            (1, "have t0 : a2 x", "have t0 : ¬ a2 x"),
        ]:
            with self.subTest(change=new):
                sources = [self.ar, self.pr]
                sources[idx] = self.change(sources[idx], old, new)
                with self.assertRaises((AssertionError, KeyError)):
                    audit.replay(*sources, self.cert, self.rows, self.clauses.copy())


class AxiomTests(unittest.TestCase):
    first = "'Erdos644.noRealSolution' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    second = ("'Erdos644.noCounterprofile' depends on axioms: [propext,\n"
              " Classical.choice,\n Quot.sound]\n")

    def test_accept(self):
        check_report(self.first + self.second)
        check_report("'Erdos644.noRealSolution' does not depend on any axioms\n"
                     "'Erdos644.noCounterprofile' does not depend on any axioms\n")

    def test_reject(self):
        base = self.first + self.second
        for log in [
            self.first.replace("propext", "sorryAx") + self.second,
            self.first + self.second.replace("propext", "sorryAx"),
            base.replace(" Classical.choice,\n", " Unknown,\n"),
            self.first,
            base + base,
            "",
            "unexpected " + base,
            base.replace("Quot.sound]", "Quot.sound] ignored"),
            base.replace("Quot.sound]", "Quot.sound, , ]"),
            base.replace("propext", "propext, propext"),
            base.replace("[propext, Classical.choice, Quot.sound]", "[]"),
            base.replace("]\n'Erdos644", "]'Erdos644"),
        ]:
            with self.subTest(log=log):
                with self.assertRaises(RuntimeError):
                    check_report(log)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    audit.locations(parser)
    opts, argv = parser.parse_known_args()
    ROOT = opts.seven.resolve()
    LIBRARY = (opts.library or ROOT.parent / "lean").resolve()
    EXPORTED = opts.exported
    unittest.main(argv=[sys.argv[0], *argv])
