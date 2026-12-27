/-! Sparse integer rows and the interface used by the generated proof.
The real instance of this interface is proved separately. No imports are needed. -/
namespace Erdos644

abbrev Row := List (Nat × Int)

def insertTerm (j : Nat) (z : Int) : Row → Row
  | [] => [(j,z)]
  | (i,w) :: a =>
    if j < i then (j,z) :: (i,w) :: a
    else if j = i then
      if z + w = 0 then a else (i,z+w) :: a
    else (i,w) :: insertTerm j z a

def addScaled (t : Int) (b : Row) : Row → Row
  | [] => b
  | (j,z) :: a => insertTerm j (t*z) (addScaled t b a)

structure Term where
  row : Row
  pos : Bool
  /-- The magnitude is one plus this field. -/
  pred : Nat

def Term.coeff (t : Term) : Int :=
  if t.pos then (t.pred.succ : Int) else -(t.pred.succ : Int)

def Term.holds (t : Term) (x : Row → Prop) : Prop :=
  if t.pos then x t.row else ¬ (x t.row)

def holds (x : Row → Prop) : List Term → Prop
  | [] => True
  | t :: ts => t.holds x ∧ holds x ts

def total : List Term → Row
  | [] => []
  | t :: ts => addScaled t.coeff (total ts) t.row

def strict : List Term → Bool
  | [] => false
  | t :: ts => (!t.pos) || strict ts

def negOne : Row := [(0,-1)]

structure Point where
  test : Row → Prop
  slack : ¬ test negOne
  sound : ∀ ts : List Term, total ts = [] → strict ts = true → holds test ts → False

theorem slack (x : Point) : ¬ x.test negOne := x.slack
theorem refute (x : Point) (ts : List Term) (hz : total ts = [])
    (hs : strict ts = true) (h : holds x.test ts) : False := x.sound ts hz hs h

end Erdos644
