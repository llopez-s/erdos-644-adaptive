"""Regression tests for the source audit and the axiom-report parser."""
from pathlib import Path
import unittest

import audit
from build import check_report

HERE = Path(__file__).resolve().parent


def read(name):
    return (HERE / (name + ".lean")).read_text(encoding="utf-8")


class SourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not __debug__:
            raise RuntimeError("Run without -O.")
        cls.st, cls.tr, cls.at, cls.cl, cls.ar, cls.pr = map(
            read, ("Statement", "Transfer", "Atoms", "Clauses", "Arithmetic", "Propagation")
        )
        path = HERE.parent / "supplement" / "certificate.txt"
        cls.cert = path.read_text(encoding="ascii").splitlines()
        _, env, trees, defs, req = audit.read_statement(cls.st, cls.tr)
        cls.info = (env, trees, defs, req)
        rows, _, clauses = audit.check_clauses(cls.at, cls.cl, cls.tr, *cls.info)
        cls.rows, cls.clauses = rows, clauses

    def change(self, text, old, new):
        self.assertIn(old, text)
        return text.replace(old, new, 1)

    def test_requirements(self):
        for old, new in [
            ("req3 : 145 < p.y", "req3 : 145 ≤ p.y"),
            ("req3 : 145 < p.y", "req3 : 145 < p.y\n  req7 : 0 ≤ p.x"),
            ("req3 : 145 < p.y", "req3 : 145 < p.y\n  hidden : False"),
            ("186 - (480 - (2 * p.y))", "186 - (480 - (3 * p.y))"),
            ("req145 : ¬ aux185 p", "req145 : aux185 p"),
            ("p.y < ((2 * (((547", "p.y ≤ ((2 * (((547"),
            ("req544 : (3 *", "req544 : (2 *"),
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
            (0, "⟨negOne, false, 10⟩", "⟨negOne, false, 9⟩"),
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
    unittest.main()
