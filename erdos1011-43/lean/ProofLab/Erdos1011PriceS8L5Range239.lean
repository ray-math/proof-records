import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range239Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range239Table : List Erdos1011PriceWitness := [
  ⟨239, 1, 3, 1, 25⟩,
  ⟨239, 2, 3, 3, 26⟩,
  ⟨239, 4, 3, 3, 26⟩,
  ⟨239, 5, 3, 3, 42⟩,
  ⟨239, 8, 3, 1, 25⟩,
  ⟨239, 9, 3, 3, 42⟩,
  ⟨239, 10, 3, 3, 42⟩,
  ⟨239, 32, 3, 3, 26⟩,
  ⟨239, 33, 3, 3, 42⟩,
  ⟨239, 34, 3, 5, 44⟩,
  ⟨239, 36, 3, 5, 44⟩,
  ⟨239, 37, 2, 6, 56⟩,
  ⟨239, 40, 3, 3, 42⟩,
  ⟨239, 41, 3, 4, 56⟩,
  ⟨239, 42, 2, 6, 56⟩,
  ⟨239, 64, 3, 3, 26⟩,
  ⟨239, 65, 3, 3, 42⟩,
  ⟨239, 66, 3, 5, 44⟩,
  ⟨239, 68, 3, 5, 44⟩,
  ⟨239, 69, 2, 6, 56⟩,
  ⟨239, 72, 3, 3, 42⟩,
  ⟨239, 73, 3, 4, 56⟩,
  ⟨239, 74, 2, 6, 56⟩,
  ⟨239, 96, 2, 6, 42⟩,
  ⟨239, 97, 2, 6, 52⟩,
  ⟨239, 98, 2, 6, 52⟩,
  ⟨239, 100, 2, 6, 52⟩,
  ⟨239, 101, 2, 6, 62⟩,
  ⟨239, 104, 2, 6, 52⟩,
  ⟨239, 105, 2, 6, 62⟩,
  ⟨239, 106, 2, 6, 62⟩,
  ⟨239, 128, 3, 3, 26⟩,
  ⟨239, 129, 3, 3, 42⟩,
  ⟨239, 130, 3, 5, 44⟩,
  ⟨239, 132, 3, 5, 44⟩,
  ⟨239, 133, 2, 6, 56⟩,
  ⟨239, 136, 3, 3, 42⟩,
  ⟨239, 137, 3, 4, 56⟩,
  ⟨239, 138, 2, 6, 56⟩,
  ⟨239, 160, 2, 6, 42⟩,
  ⟨239, 161, 2, 6, 52⟩,
  ⟨239, 162, 2, 6, 52⟩,
  ⟨239, 164, 2, 6, 52⟩,
  ⟨239, 165, 2, 6, 62⟩,
  ⟨239, 168, 2, 6, 52⟩,
  ⟨239, 169, 2, 6, 62⟩,
  ⟨239, 170, 2, 6, 62⟩,
  ⟨239, 192, 2, 6, 42⟩,
  ⟨239, 193, 2, 6, 52⟩,
  ⟨239, 194, 2, 6, 52⟩,
  ⟨239, 196, 2, 6, 52⟩,
  ⟨239, 197, 2, 6, 62⟩,
  ⟨239, 200, 2, 6, 52⟩,
  ⟨239, 201, 2, 6, 62⟩,
  ⟨239, 202, 2, 6, 62⟩,
  ⟨239, 224, 2, 6, 52⟩,
  ⟨239, 225, 0, 10, 58⟩,
  ⟨239, 226, 0, 10, 58⟩,
  ⟨239, 228, 0, 10, 58⟩,
  ⟨239, 229, 0, 8, 62⟩,
  ⟨239, 232, 0, 10, 58⟩,
  ⟨239, 233, 0, 8, 62⟩,
  ⟨239, 234, 0, 8, 62⟩,
  ⟨240, 16, 6, 4, 22⟩,
  ⟨240, 32, 6, 6, 24⟩,
  ⟨240, 48, 6, 6, 36⟩,
  ⟨240, 64, 6, 6, 24⟩,
  ⟨240, 80, 6, 6, 36⟩,
  ⟨240, 96, 4, 8, 38⟩,
  ⟨240, 112, 4, 8, 42⟩,
  ⟨240, 128, 6, 6, 24⟩,
  ⟨240, 144, 6, 6, 36⟩,
  ⟨240, 160, 4, 8, 38⟩,
  ⟨240, 176, 4, 8, 42⟩,
  ⟨240, 192, 4, 8, 38⟩,
  ⟨240, 208, 4, 8, 42⟩,
  ⟨240, 224, 0, 10, 40⟩,
  ⟨240, 240, 0, 10, 40⟩]

theorem erdos1011PriceS8L5Range239Keys : erdos1011PriceS8L5Range239Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range239Domain 239 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range239Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range239Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range239 {R J : Nat}
    (hR : 239 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range239Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range239Keys erdos1011PriceS8L5Range239Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range239
