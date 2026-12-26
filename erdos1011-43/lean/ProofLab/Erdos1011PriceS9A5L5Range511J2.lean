import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range511J2Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (458 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range511J2Table : List Erdos1011PriceWitness := [
  ⟨511, 458, 2, 8, 82⟩,
  ⟨511, 464, 2, 6, 72⟩,
  ⟨511, 466, 2, 8, 82⟩,
  ⟨511, 468, 2, 8, 82⟩,
  ⟨511, 480, 0, 10, 70⟩,
  ⟨511, 481, 0, 10, 70⟩,
  ⟨511, 482, 0, 10, 70⟩,
  ⟨511, 484, 0, 10, 70⟩,
  ⟨511, 488, 0, 10, 70⟩,
  ⟨511, 496, 0, 10, 70⟩]

theorem erdos1011PriceS9A5L5Range511J2Keys : erdos1011PriceS9A5L5Range511J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range511J2Domain 511 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range511J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range511J2Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range511J2 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hJrange : 458 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L5Range511J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range511J2Keys erdos1011PriceS9A5L5Range511J2Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range511J2
