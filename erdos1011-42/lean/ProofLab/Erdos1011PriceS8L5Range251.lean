import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range251Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range251Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 3, 3, 26⟩,
  ⟨251, 2, 3, 1, 25⟩,
  ⟨251, 8, 3, 1, 25⟩,
  ⟨251, 9, 3, 3, 42⟩,
  ⟨251, 10, 3, 3, 42⟩,
  ⟨251, 16, 3, 3, 26⟩,
  ⟨251, 18, 3, 3, 42⟩,
  ⟨251, 32, 3, 3, 26⟩,
  ⟨251, 33, 3, 5, 44⟩,
  ⟨251, 34, 3, 3, 42⟩,
  ⟨251, 40, 3, 3, 42⟩,
  ⟨251, 41, 2, 6, 56⟩,
  ⟨251, 42, 3, 4, 56⟩,
  ⟨251, 48, 3, 5, 44⟩,
  ⟨251, 50, 2, 6, 56⟩,
  ⟨251, 64, 3, 3, 26⟩,
  ⟨251, 65, 3, 5, 44⟩,
  ⟨251, 66, 3, 3, 42⟩,
  ⟨251, 72, 3, 3, 42⟩,
  ⟨251, 73, 2, 6, 56⟩,
  ⟨251, 74, 3, 4, 56⟩,
  ⟨251, 80, 3, 5, 44⟩,
  ⟨251, 82, 2, 6, 56⟩,
  ⟨251, 96, 2, 6, 42⟩,
  ⟨251, 97, 2, 6, 52⟩,
  ⟨251, 98, 2, 6, 52⟩,
  ⟨251, 104, 2, 6, 52⟩,
  ⟨251, 105, 2, 6, 62⟩,
  ⟨251, 106, 2, 6, 62⟩,
  ⟨251, 112, 2, 6, 52⟩,
  ⟨251, 114, 2, 6, 62⟩,
  ⟨251, 128, 3, 3, 26⟩,
  ⟨251, 129, 3, 5, 44⟩,
  ⟨251, 130, 3, 3, 42⟩,
  ⟨251, 136, 3, 3, 42⟩,
  ⟨251, 137, 2, 6, 56⟩,
  ⟨251, 138, 3, 4, 56⟩,
  ⟨251, 144, 3, 5, 44⟩,
  ⟨251, 146, 2, 6, 56⟩,
  ⟨251, 160, 2, 6, 42⟩,
  ⟨251, 161, 2, 6, 52⟩,
  ⟨251, 162, 2, 6, 52⟩,
  ⟨251, 168, 2, 6, 52⟩,
  ⟨251, 169, 2, 6, 62⟩,
  ⟨251, 170, 2, 6, 62⟩,
  ⟨251, 176, 2, 6, 52⟩,
  ⟨251, 178, 2, 6, 62⟩,
  ⟨251, 192, 2, 6, 42⟩,
  ⟨251, 193, 2, 6, 52⟩,
  ⟨251, 194, 2, 6, 52⟩,
  ⟨251, 200, 2, 6, 52⟩,
  ⟨251, 201, 2, 6, 62⟩,
  ⟨251, 202, 2, 6, 62⟩,
  ⟨251, 208, 2, 6, 52⟩,
  ⟨251, 210, 2, 6, 62⟩,
  ⟨251, 224, 2, 6, 52⟩,
  ⟨251, 225, 0, 10, 58⟩,
  ⟨251, 226, 0, 10, 58⟩,
  ⟨251, 232, 0, 10, 58⟩,
  ⟨251, 233, 0, 8, 62⟩,
  ⟨251, 234, 0, 8, 62⟩,
  ⟨251, 240, 0, 10, 58⟩,
  ⟨251, 242, 0, 8, 62⟩]

theorem erdos1011PriceS8L5Range251Keys : erdos1011PriceS8L5Range251Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range251Domain 251 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range251Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range251Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range251 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range251Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range251Keys erdos1011PriceS8L5Range251Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range251
