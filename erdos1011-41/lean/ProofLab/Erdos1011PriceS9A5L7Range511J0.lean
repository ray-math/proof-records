import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range511J0Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 324))
def erdos1011PriceS9A5L7Range511J0Table : List Erdos1011PriceWitness := [
  ⟨511, 1, 2, 2, 18⟩,
  ⟨511, 2, 2, 2, 18⟩,
  ⟨511, 4, 2, 2, 18⟩,
  ⟨511, 5, 2, 4, 36⟩,
  ⟨511, 8, 2, 2, 18⟩,
  ⟨511, 9, 2, 4, 36⟩,
  ⟨511, 10, 2, 4, 36⟩,
  ⟨511, 16, 2, 2, 18⟩,
  ⟨511, 17, 2, 4, 36⟩,
  ⟨511, 18, 2, 4, 36⟩,
  ⟨511, 20, 2, 4, 36⟩,
  ⟨511, 21, 2, 6, 54⟩,
  ⟨511, 32, 2, 2, 18⟩,
  ⟨511, 33, 2, 4, 36⟩,
  ⟨511, 34, 2, 4, 36⟩,
  ⟨511, 36, 2, 4, 36⟩,
  ⟨511, 37, 2, 6, 54⟩,
  ⟨511, 40, 2, 4, 36⟩,
  ⟨511, 41, 2, 6, 54⟩,
  ⟨511, 42, 2, 6, 54⟩,
  ⟨511, 64, 2, 2, 18⟩,
  ⟨511, 66, 2, 4, 36⟩,
  ⟨511, 68, 2, 4, 36⟩,
  ⟨511, 72, 2, 4, 36⟩,
  ⟨511, 74, 2, 6, 54⟩,
  ⟨511, 80, 2, 4, 36⟩,
  ⟨511, 82, 2, 6, 54⟩,
  ⟨511, 84, 2, 6, 54⟩,
  ⟨511, 128, 2, 2, 18⟩,
  ⟨511, 129, 2, 4, 36⟩,
  ⟨511, 130, 2, 4, 36⟩,
  ⟨511, 132, 2, 4, 36⟩,
  ⟨511, 133, 2, 6, 54⟩,
  ⟨511, 136, 2, 4, 36⟩,
  ⟨511, 137, 2, 6, 54⟩,
  ⟨511, 138, 2, 6, 54⟩,
  ⟨511, 144, 2, 4, 36⟩,
  ⟨511, 145, 2, 6, 54⟩,
  ⟨511, 146, 2, 6, 54⟩,
  ⟨511, 148, 2, 6, 54⟩,
  ⟨511, 149, 2, 6, 68⟩,
  ⟨511, 160, 2, 4, 36⟩,
  ⟨511, 161, 2, 6, 54⟩,
  ⟨511, 162, 2, 6, 54⟩,
  ⟨511, 164, 2, 6, 54⟩,
  ⟨511, 165, 2, 6, 68⟩,
  ⟨511, 168, 2, 6, 54⟩,
  ⟨511, 169, 2, 6, 68⟩,
  ⟨511, 170, 2, 6, 68⟩,
  ⟨511, 192, 2, 4, 36⟩,
  ⟨511, 194, 2, 6, 54⟩,
  ⟨511, 196, 2, 6, 54⟩,
  ⟨511, 200, 2, 6, 54⟩,
  ⟨511, 202, 2, 6, 68⟩,
  ⟨511, 208, 2, 6, 54⟩,
  ⟨511, 210, 2, 6, 68⟩,
  ⟨511, 212, 2, 6, 68⟩,
  ⟨511, 256, 2, 2, 18⟩,
  ⟨511, 257, 2, 4, 36⟩,
  ⟨511, 258, 2, 4, 36⟩,
  ⟨511, 260, 2, 4, 36⟩,
  ⟨511, 261, 2, 6, 54⟩,
  ⟨511, 264, 2, 4, 36⟩,
  ⟨511, 265, 2, 6, 54⟩,
  ⟨511, 266, 2, 6, 54⟩,
  ⟨511, 272, 2, 4, 36⟩,
  ⟨511, 273, 2, 6, 54⟩,
  ⟨511, 274, 2, 6, 54⟩,
  ⟨511, 276, 2, 6, 54⟩,
  ⟨511, 277, 2, 6, 68⟩,
  ⟨511, 288, 2, 4, 36⟩,
  ⟨511, 289, 2, 6, 54⟩,
  ⟨511, 290, 2, 6, 54⟩,
  ⟨511, 292, 2, 6, 54⟩,
  ⟨511, 293, 2, 6, 68⟩,
  ⟨511, 296, 2, 6, 54⟩,
  ⟨511, 297, 2, 6, 68⟩,
  ⟨511, 298, 2, 6, 68⟩,
  ⟨511, 320, 2, 4, 36⟩,
  ⟨511, 322, 2, 6, 54⟩]

theorem erdos1011PriceS9A5L7Range511J0Keys : erdos1011PriceS9A5L7Range511J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range511J0Domain 511 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range511J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range511J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range511J0 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hJrange : 0 ≤ J ∧ J < 324)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L7Range511J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range511J0Keys erdos1011PriceS9A5L7Range511J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range511J0
