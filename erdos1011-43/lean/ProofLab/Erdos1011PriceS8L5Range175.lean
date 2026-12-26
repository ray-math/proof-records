import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range175Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range175Table : List Erdos1011PriceWitness := [
  ⟨175, 1, 4, 2, 32⟩,
  ⟨175, 2, 4, 4, 32⟩,
  ⟨175, 4, 4, 4, 32⟩,
  ⟨175, 5, 4, 4, 50⟩,
  ⟨175, 8, 4, 2, 32⟩,
  ⟨175, 9, 4, 4, 50⟩,
  ⟨175, 10, 4, 4, 50⟩,
  ⟨175, 32, 4, 4, 32⟩,
  ⟨175, 33, 4, 4, 50⟩,
  ⟨175, 34, 4, 6, 50⟩,
  ⟨175, 36, 4, 6, 50⟩,
  ⟨175, 37, 4, 6, 62⟩,
  ⟨175, 40, 4, 4, 50⟩,
  ⟨175, 41, 4, 6, 62⟩,
  ⟨175, 42, 4, 6, 62⟩,
  ⟨175, 128, 4, 4, 32⟩,
  ⟨175, 129, 4, 4, 50⟩,
  ⟨175, 130, 4, 6, 50⟩,
  ⟨175, 132, 4, 6, 50⟩,
  ⟨175, 133, 4, 6, 62⟩,
  ⟨175, 136, 4, 4, 50⟩,
  ⟨175, 137, 4, 6, 62⟩,
  ⟨175, 138, 4, 6, 62⟩,
  ⟨175, 160, 4, 6, 50⟩,
  ⟨175, 161, 3, 7, 61⟩,
  ⟨175, 162, 2, 8, 60⟩,
  ⟨175, 164, 2, 8, 60⟩,
  ⟨175, 165, 2, 8, 64⟩,
  ⟨175, 168, 3, 7, 61⟩,
  ⟨175, 169, 2, 8, 66⟩,
  ⟨175, 170, 2, 8, 64⟩,
  ⟨176, 16, 8, 6, 22⟩,
  ⟨176, 32, 8, 8, 24⟩,
  ⟨176, 48, 8, 8, 32⟩,
  ⟨176, 128, 8, 8, 24⟩,
  ⟨176, 144, 8, 8, 32⟩,
  ⟨176, 160, 4, 10, 32⟩,
  ⟨176, 176, 0, 10, 30⟩,
  ⟨177, 1, 6, 6, 28⟩,
  ⟨177, 16, 6, 6, 28⟩,
  ⟨177, 32, 6, 6, 28⟩,
  ⟨177, 33, 6, 8, 42⟩,
  ⟨177, 48, 6, 8, 42⟩,
  ⟨177, 128, 6, 6, 28⟩,
  ⟨177, 129, 6, 8, 42⟩,
  ⟨177, 144, 6, 8, 42⟩,
  ⟨177, 160, 4, 8, 42⟩,
  ⟨177, 161, 4, 8, 46⟩,
  ⟨177, 176, 4, 8, 46⟩,
  ⟨178, 2, 8, 4, 30⟩,
  ⟨178, 16, 8, 4, 30⟩,
  ⟨178, 18, 6, 6, 44⟩,
  ⟨178, 32, 6, 8, 30⟩,
  ⟨178, 34, 6, 8, 44⟩,
  ⟨178, 48, 6, 8, 44⟩,
  ⟨178, 50, 6, 8, 46⟩,
  ⟨178, 128, 6, 8, 30⟩,
  ⟨178, 130, 6, 8, 44⟩,
  ⟨178, 144, 6, 8, 44⟩,
  ⟨178, 146, 6, 8, 46⟩,
  ⟨178, 160, 4, 8, 40⟩,
  ⟨178, 162, 2, 8, 44⟩,
  ⟨178, 176, 2, 8, 44⟩,
  ⟨178, 178, 0, 10, 40⟩]

theorem erdos1011PriceS8L5Range175Keys : erdos1011PriceS8L5Range175Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range175Domain 175 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range175Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range175Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range175 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range175Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range175Keys erdos1011PriceS8L5Range175Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range175
