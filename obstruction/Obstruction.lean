import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-!
Two residual families at an eight-edge obstruction, Theorem 1.
The family is a set of finite subsets of an arbitrary type.
The labels on a finite part of the ground set encode disjoint regions.
-/

namespace Erdos644.Obstruction

open Finset
variable {α : Type*} [DecidableEq α]

def Hits (x y : α) (E : Finset α) : Prop := x ∈ E ∨ y ∈ E

/-- Lists with repeats cover all nonempty samples of at most seven edges. -/
def P7 (H : Set (Finset α)) : Prop :=
  ∀ F ∈ H, ∀ I ∈ H, ∀ J ∈ H, ∀ K ∈ H, ∀ U ∈ H, ∀ V ∈ H, ∀ W ∈ H,
  ∃ x y : α, Hits x y F ∧ Hits x y I ∧ Hits x y J ∧ Hits x y K ∧
             Hits x y U ∧ Hits x y V ∧ Hits x y W

def Avoids (H : Set (Finset α)) (t : ℕ) : Prop :=
  ∀ S : Finset α, S.card < t → ∃ E ∈ H, Disjoint E S

def Mandatory (H : Set (Finset α)) (A : Finset α) : Prop :=
  ∃ F ∈ H, ∃ I ∈ H, ∃ J ∈ H, ∃ K ∈ H,
  ∀ x y, Hits x y F → Hits x y I → Hits x y J → Hits x y K → Hits x y A

theorem residual {H : Set (Finset α)} {A U V : Finset α} {t : ℕ}
    (loc : P7 H) (hi : Avoids H t) (need : Mandatory H A)
    (hu : U ∈ H) (hv : V ∈ H) (u : Disjoint U A) (v : Disjoint V A) :
    t ≤ A.card + (U ∩ V).card := by
  by_contra ht
  have hc := card_union_le A (U ∩ V)
  obtain ⟨W, hw, w⟩ := hi (A ∪ (U ∩ V)) (by omega)
  obtain ⟨F, hf, I, hii, J, hj, K, hk, useA⟩ := need
  obtain ⟨x, y, hF, hI, hJ, hK, hU, hV, hW⟩ := loc F hf I hii J hj K hk U hu V hv W hw
  have hit := useA x y hF hI hJ hK
  simp only [Hits] at hit hU hV hW
  rw [disjoint_left] at u v w
  simp only [mem_union, mem_inter] at w
  grind

omit [DecidableEq α] in
lemma smallPart (E : Finset α) (n : ℕ) (hn : n ≤ E.card) :
    ∃ B : Finset α, B ⊆ E ∧ B.card = n := by
  obtain ⟨B, _, h, e⟩ := exists_subsuperset_card_eq (empty_subset E)
    (show (∅ : Finset α).card ≤ n by simp) hn
  exact ⟨B, h, e⟩

lemma traceLimit {E S B : Finset α} (sb : B ⊆ S) (h : Disjoint E B) :
    (E ∩ S).card + B.card ≤ S.card := by
  have u : Disjoint (E ∩ S) B := by
    exact disjoint_left.mpr fun _ hx => disjoint_left.mp h (mem_inter.mp hx).1
  rw [← card_union_of_disjoint u]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with lx | rx
  · exact (mem_inter.mp lx).2
  · exact sb rx

lemma splitTrace {E S T : Finset α} (h : Disjoint S T) :
    (E ∩ (S ∪ T)).card = (E ∩ S).card + (E ∩ T).card := by
  have hd : Disjoint (E ∩ S) (E ∩ T) := disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp h (mem_inter.mp hx).2 (mem_inter.mp hy).2
  rw [← card_union_of_disjoint hd]
  congr 1
  ext x
  simp only [mem_inter, mem_union]
  grind

lemma traceThree {L A : Finset α} (avoid : Disjoint L A) (B C P : Finset α) :
    (L ∩ (A ∪ B ∪ C ∪ P)).card ≤
    (L ∩ B).card + (L ∩ C).card + (L ∩ P).card := by
  have sub : L ∩ (A ∪ B ∪ C ∪ P) ⊆ L ∩ B ∪ L ∩ C ∪ L ∩ P := by
    intro x hx
    simp only [mem_inter, mem_union] at hx ⊢
    have := disjoint_left.mp avoid hx.1
    grind
  have h₁ := card_le_card sub
  have h₂ := card_union_le (L ∩ B) (L ∩ C)
  have h₃ := card_union_le (L ∩ B ∪ L ∩ C) (L ∩ P)
  omega

lemma outside (M U V : Finset α) :
    (M \ (U ∪ V)).card + (M ∩ U).card + (M ∩ V).card =
      M.card + (M ∩ (U ∩ V)).card := by
  have h := card_union_add_card_inter (M ∩ U) (M ∩ V)
  have h₁ : M ∩ U ∪ M ∩ V = M ∩ (U ∪ V) := by
    ext x; simp only [mem_inter, mem_union]; grind
  have h₂ : (M ∩ U) ∩ (M ∩ V) = M ∩ (U ∩ V) := by
    ext x; simp only [mem_inter]; grind
  rw [h₁, h₂] at h
  have h₃ := card_sdiff_add_card_inter M (U ∪ V)
  omega

/-- Labels for the thirteen mutually disjoint parts in (1). -/
inductive Part
  | a0 | a1 | a2 | b1 | b2 | b3 | d | p11 | p12 | p13 | p21 | p22 | p23
  deriving DecidableEq

open Part

structure Frame (α : Type*) where
  domain : Finset α
  label : α → Part

namespace Frame
variable (f : Frame α)

def region (i : Part) := f.domain.filter fun x => f.label x = i

def F := f.region a0 ∪ f.region a1 ∪ f.region a2 ∪ f.region d
def G := f.region b1 ∪ f.region b2 ∪ f.region b3 ∪ f.region d
def E11 := f.region a1 ∪ f.region b2 ∪ f.region b3 ∪ f.region p11
def E12 := f.region a1 ∪ f.region b1 ∪ f.region b3 ∪ f.region p12
def E13 := f.region a1 ∪ f.region b1 ∪ f.region b2 ∪ f.region p13
def E21 := f.region a2 ∪ f.region b2 ∪ f.region b3 ∪ f.region p21
def E22 := f.region a2 ∪ f.region b1 ∪ f.region b3 ∪ f.region p22
def E23 := f.region a2 ∪ f.region b1 ∪ f.region b2 ∪ f.region p23

def Present (H : Set (Finset α)) : Prop :=
  f.F ∈ H ∧ f.G ∈ H ∧ f.E11 ∈ H ∧ f.E12 ∈ H ∧ f.E13 ∈ H ∧
  f.E21 ∈ H ∧ f.E22 ∈ H ∧ f.E23 ∈ H

def Sizes (a : ℕ) : Prop :=
  (f.region a1).card = 2*a ∧ (f.region a2).card = 2*a ∧
  (f.region b1).card = 2*a ∧ (f.region b2).card = 2*a ∧
  (f.region b3).card = 2*a

-- No size assumptions on the remaining labels are needed.
lemma forced {H : Set (Finset α)} (he : f.Present H) :
    Mandatory H (f.region a1) ∧ Mandatory H (f.region a2) := by
  obtain ⟨hf, _, h11, h12, h13, h21, h22, h23⟩ := he
  constructor
  · refine ⟨_, hf, _, h11, _, h12, _, h13, ?_⟩
    intro x y hF hI hJ hK
    simp only [Hits, F, E11, E12, E13, region, mem_filter, mem_union] at hF hI hJ hK ⊢
    grind
  · refine ⟨_, hf, _, h21, _, h22, _, h23, ?_⟩
    intro x y hF hI hJ hK
    simp only [Hits, F, E21, E22, E23, region, mem_filter, mem_union] at hF hI hJ hK ⊢
    grind

def S := f.region b2 ∪ f.region b3
def T := f.region b1 ∪ f.region b2 ∪ f.region b3 ∪ f.region p12 ∪
         f.region p13 ∪ f.region p22 ∪ f.region p23

lemma special : f.G ∩ f.E21 = f.S := by
  ext x
  simp only [S, G, E21, region, mem_union, mem_inter, mem_filter]
  grind

lemma sumTrace (L : Finset α) :
    (L ∩ f.T).card = (L ∩ f.region b1).card + (L ∩ f.region b2).card +
      (L ∩ f.region b3).card + (L ∩ f.region p12).card + (L ∩ f.region p13).card +
      (L ∩ f.region p22).card + (L ∩ f.region p23).card := by
  unfold T
  have add := @splitTrace α _ L
  rw [add, add, add, add, add, add]
  all_goals
    rw [disjoint_left]
    simp only [region, mem_filter, mem_union]
    grind

lemma overlap (L M : Finset α) (hc : Disjoint L (f.region a2)) :
    (L ∩ M).card ≤ (M \ (f.G ∪ f.E21)).card + (L ∩ f.region b1).card +
      (M ∩ f.S).card + (L \ f.T).card := by
  let X := M \ (f.G ∪ f.E21)
  let Y := L ∩ f.region b1
  let Z := M ∩ f.S
  let W := L \ f.T
  have hs : L ∩ M ⊆ X ∪ Y ∪ Z ∪ W := by
    intro v hv
    have hn := fun q : v ∈ L => disjoint_left.mp hc q
    simp only [X, Y, Z, W, S, T, E21, G, region, mem_inter, mem_union, mem_sdiff, mem_filter]
      at hv hn ⊢
    grind
  have h₀ := card_le_card hs
  have h₁ := card_union_le X Y
  have h₂ := card_union_le (X ∪ Y) Z
  have h₃ := card_union_le (X ∪ Y ∪ Z) W
  change _ ≤ X.card + Y.card + Z.card + W.card
  omega

theorem numerical {H : Set (Finset α)} {a t : ℕ} (apos : 0 < a)
    (rank : ∀ E ∈ H, (E : Finset α).card ≤ 7*a)
    (loc : P7 H) (hi : Avoids H t) (he : f.Present H)
    (sz : f.Sizes a) : 13*t ≤ 68*a + 6 := by
  by_cases small : t ≤ 4*a+1
  · omega
  obtain ⟨need₁, need₂⟩ := f.forced he
  obtain ⟨_, g, _, e12, e13, e21, e22, e23⟩ := he
  obtain ⟨h₁, h₂, b₁, b₂, b₃⟩ := sz
  have gFree : Disjoint f.G (f.region a1) := by
    rw [disjoint_left]; simp only [G, region, mem_filter, mem_union]; grind
  have eFree : Disjoint f.E21 (f.region a1) := by
    rw [disjoint_left]; simp only [E21, region, mem_filter, mem_union]; grind
  have hs : f.S.card = 4*a := by
    unfold S
    rw [card_union_of_disjoint, b₂, b₃]
    · omega
    · rw [disjoint_left]; simp only [region, mem_filter]; grind
  have ht := residual loc hi need₁ g e21 gFree eFree
  rw [f.special] at ht
  -- First reply.
  obtain ⟨B, sb, nb⟩ := smallPart (f.region b1) (t-4*a-1) (by omega)
  obtain ⟨L, l, dl⟩ := hi (f.region a1 ∪ f.region a2 ∪ B) (by
    have hu := card_union_le (f.region a1) (f.region a2)
    have hv := card_union_le (f.region a1 ∪ f.region a2) B
    omega)
  rw [disjoint_union_right, disjoint_union_right] at dl
  obtain ⟨⟨la, lc⟩, lb⟩ := dl
  have ba := traceLimit sb lb
  have bb := card_le_card (show L ∩ f.region b2 ⊆ f.region b2 from fun _ h => (mem_inter.mp h).2)
  have bc := card_le_card (show L ∩ f.region b3 ⊆ f.region b3 from fun _ h => (mem_inter.mp h).2)
  have rl := rank _ l
  have r12 := residual loc hi need₂ l e12 lc (by
    rw [disjoint_left]; simp only [E12, region, mem_filter, mem_union]; grind)
  have u12 := traceThree la (f.region b1) (f.region b3) (f.region p12)
  unfold E12 at r12
  have r13 := residual loc hi need₂ l e13 lc (by
    rw [disjoint_left]; simp only [E13, region, mem_filter, mem_union]; grind)
  have u13 := traceThree la (f.region b1) (f.region b2) (f.region p13)
  unfold E13 at r13
  have r22 := residual loc hi need₁ l e22 la (by
    rw [disjoint_left]; simp only [E22, region, mem_filter, mem_union]; grind)
  have u22 := traceThree lc (f.region b1) (f.region b3) (f.region p22)
  unfold E22 at r22
  have r23 := residual loc hi need₁ l e23 la (by
    rw [disjoint_left]; simp only [E23, region, mem_filter, mem_union]; grind)
  have u23 := traceThree lc (f.region b1) (f.region b2) (f.region p23)
  unfold E23 at r23
  have packed := f.sumTrace L
  have rl' := card_sdiff_add_card_inter L f.T
  have unused : (L \ f.T).card + 7*t ≤ 37*a+3 := by omega
  clear rl' packed u12 u13 u22 u23 r12 r13 r22 r23 bb bc
  -- Second reply.
  obtain ⟨D, sd, nd⟩ := smallPart f.S (t-2*a-1) (by omega)
  obtain ⟨M, m, dm⟩ := hi (f.region a1 ∪ D) (by
    have := card_union_le (f.region a1) D
    omega)
  rw [disjoint_union_right] at dm
  have rm := rank _ m
  have cut := traceLimit sd dm.2
  have rG := residual loc hi need₁ m g dm.1 gFree
  have rV := residual loc hi need₁ m e21 dm.1 eFree
  have out := outside M f.G f.E21
  rw [f.special] at out
  have last := residual loc hi need₁ l m la dm.1
  have bound := f.overlap L M lc
  omega

/-- Existence of a finite cover of the entire, possibly infinite, family. -/
theorem obstruction {H : Set (Finset α)} {a : ℕ} (apos : 0 < a)
    (rank : ∀ E ∈ H, (E : Finset α).card ≤ 7*a)
    (loc : P7 H) (he : f.Present H) (sz : f.Sizes a) :
    ∃ C : Finset α, C.card ≤ (68*a + 6)/13 ∧ ∀ E ∈ H, ∃ x ∈ C, x ∈ E := by
  classical
  by_contra ht
  have hi : Avoids H ((68*a+6)/13 + 1) := by
    intro S h
    by_contra he'
    apply ht
    refine ⟨S, by omega, ?_⟩
    intro E hE
    by_contra hx
    apply he'
    refine ⟨E, hE, disjoint_left.mpr ?_⟩
    exact fun x he₁ hs => hx ⟨x, hs, he₁⟩
  have := f.numerical apos rank loc hi he sz
  omega

#print axioms obstruction
end Frame
end Erdos644.Obstruction
