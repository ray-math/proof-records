import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range511J0Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 229))
def erdos1011PriceS9A5L5Range511J0Table : List Erdos1011PriceWitness := [
  ⟨511, 1, 2, 2, 18⟩,
  ⟨511, 2, 2, 2, 18⟩,
  ⟨511, 4, 2, 2, 18⟩,
  ⟨511, 5, 2, 4, 36⟩,
  ⟨511, 8, 2, 2, 18⟩,
  ⟨511, 9, 2, 4, 36⟩,
  ⟨511, 10, 2, 4, 36⟩,
  ⟨511, 16, 2, 2, 18⟩,
  ⟨511, 18, 2, 4, 36⟩,
  ⟨511, 20, 2, 4, 36⟩,
  ⟨511, 32, 2, 2, 18⟩,
  ⟨511, 33, 2, 4, 36⟩,
  ⟨511, 34, 2, 4, 36⟩,
  ⟨511, 36, 2, 4, 36⟩,
  ⟨511, 37, 2, 6, 54⟩,
  ⟨511, 40, 2, 4, 36⟩,
  ⟨511, 41, 2, 6, 54⟩,
  ⟨511, 42, 2, 6, 54⟩,
  ⟨511, 48, 2, 4, 36⟩,
  ⟨511, 50, 2, 6, 54⟩,
  ⟨511, 52, 2, 6, 54⟩,
  ⟨511, 64, 2, 2, 18⟩,
  ⟨511, 65, 2, 4, 36⟩,
  ⟨511, 66, 2, 4, 36⟩,
  ⟨511, 68, 2, 4, 36⟩,
  ⟨511, 69, 2, 6, 54⟩,
  ⟨511, 72, 2, 4, 36⟩,
  ⟨511, 73, 2, 6, 54⟩,
  ⟨511, 74, 2, 6, 54⟩,
  ⟨511, 80, 2, 4, 36⟩,
  ⟨511, 82, 2, 6, 54⟩,
  ⟨511, 84, 2, 6, 54⟩,
  ⟨511, 96, 2, 4, 36⟩,
  ⟨511, 97, 2, 6, 54⟩,
  ⟨511, 98, 2, 6, 54⟩,
  ⟨511, 100, 2, 6, 54⟩,
  ⟨511, 101, 2, 6, 70⟩,
  ⟨511, 104, 2, 6, 54⟩,
  ⟨511, 105, 2, 6, 70⟩,
  ⟨511, 106, 2, 6, 70⟩,
  ⟨511, 112, 2, 6, 54⟩,
  ⟨511, 114, 2, 6, 70⟩,
  ⟨511, 116, 2, 6, 70⟩,
  ⟨511, 128, 2, 2, 18⟩,
  ⟨511, 129, 2, 4, 36⟩,
  ⟨511, 130, 2, 4, 36⟩,
  ⟨511, 132, 2, 4, 36⟩,
  ⟨511, 133, 2, 6, 54⟩,
  ⟨511, 136, 2, 4, 36⟩,
  ⟨511, 137, 2, 6, 54⟩,
  ⟨511, 138, 2, 6, 54⟩,
  ⟨511, 144, 2, 4, 36⟩,
  ⟨511, 146, 2, 6, 54⟩,
  ⟨511, 148, 2, 6, 54⟩,
  ⟨511, 160, 2, 4, 36⟩,
  ⟨511, 161, 2, 6, 54⟩,
  ⟨511, 162, 2, 6, 54⟩,
  ⟨511, 164, 2, 6, 54⟩,
  ⟨511, 165, 2, 6, 70⟩,
  ⟨511, 168, 2, 6, 54⟩,
  ⟨511, 169, 2, 6, 70⟩,
  ⟨511, 170, 2, 6, 70⟩,
  ⟨511, 176, 2, 6, 54⟩,
  ⟨511, 178, 2, 6, 70⟩,
  ⟨511, 180, 2, 6, 70⟩,
  ⟨511, 192, 2, 4, 36⟩,
  ⟨511, 193, 2, 6, 54⟩,
  ⟨511, 194, 2, 6, 54⟩,
  ⟨511, 196, 2, 6, 54⟩,
  ⟨511, 197, 2, 6, 70⟩,
  ⟨511, 200, 2, 6, 54⟩,
  ⟨511, 201, 2, 6, 70⟩,
  ⟨511, 202, 2, 6, 70⟩,
  ⟨511, 208, 2, 6, 54⟩,
  ⟨511, 210, 2, 6, 70⟩,
  ⟨511, 212, 2, 6, 70⟩,
  ⟨511, 224, 2, 6, 54⟩,
  ⟨511, 225, 2, 6, 72⟩,
  ⟨511, 226, 2, 6, 72⟩,
  ⟨511, 228, 2, 6, 72⟩]

theorem erdos1011PriceS9A5L5Range511J0Keys : erdos1011PriceS9A5L5Range511J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range511J0Domain 511 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range511J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range511J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range511J0 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hJrange : 0 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L5Range511J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range511J0Keys erdos1011PriceS9A5L5Range511J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range511J0
