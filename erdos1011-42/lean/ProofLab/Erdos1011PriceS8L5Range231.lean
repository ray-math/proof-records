import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range231Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 4, 2, 24⟩,
  ⟨231, 2, 4, 4, 24⟩,
  ⟨231, 4, 4, 2, 24⟩,
  ⟨231, 5, 3, 4, 40⟩,
  ⟨231, 32, 4, 4, 24⟩,
  ⟨231, 33, 3, 5, 42⟩,
  ⟨231, 34, 3, 5, 42⟩,
  ⟨231, 36, 3, 5, 42⟩,
  ⟨231, 37, 3, 5, 51⟩,
  ⟨231, 64, 4, 4, 24⟩,
  ⟨231, 65, 3, 5, 42⟩,
  ⟨231, 66, 3, 5, 42⟩,
  ⟨231, 68, 3, 5, 42⟩,
  ⟨231, 69, 3, 5, 51⟩,
  ⟨231, 96, 3, 5, 42⟩,
  ⟨231, 97, 3, 6, 53⟩,
  ⟨231, 98, 2, 8, 54⟩,
  ⟨231, 100, 3, 6, 53⟩,
  ⟨231, 101, 3, 7, 59⟩,
  ⟨231, 128, 4, 4, 24⟩,
  ⟨231, 129, 3, 5, 42⟩,
  ⟨231, 130, 3, 5, 42⟩,
  ⟨231, 132, 3, 5, 42⟩,
  ⟨231, 133, 3, 5, 51⟩,
  ⟨231, 160, 3, 5, 42⟩,
  ⟨231, 161, 3, 6, 53⟩,
  ⟨231, 162, 2, 8, 54⟩,
  ⟨231, 164, 3, 6, 53⟩,
  ⟨231, 165, 3, 7, 59⟩,
  ⟨231, 192, 3, 5, 42⟩,
  ⟨231, 193, 3, 6, 53⟩,
  ⟨231, 194, 2, 8, 54⟩,
  ⟨231, 196, 3, 6, 53⟩,
  ⟨231, 197, 3, 7, 59⟩,
  ⟨231, 224, 2, 8, 50⟩,
  ⟨231, 225, 0, 10, 56⟩,
  ⟨231, 226, 0, 10, 56⟩,
  ⟨231, 228, 0, 10, 56⟩,
  ⟨231, 229, 0, 8, 60⟩,
  ⟨232, 8, 6, 4, 22⟩,
  ⟨232, 32, 6, 6, 24⟩,
  ⟨232, 40, 6, 6, 36⟩,
  ⟨232, 64, 6, 6, 24⟩,
  ⟨232, 72, 6, 6, 36⟩,
  ⟨232, 96, 4, 8, 38⟩,
  ⟨232, 104, 4, 8, 42⟩,
  ⟨232, 128, 6, 6, 24⟩,
  ⟨232, 136, 6, 6, 36⟩,
  ⟨232, 160, 4, 8, 38⟩,
  ⟨232, 168, 4, 8, 42⟩,
  ⟨232, 192, 4, 8, 38⟩,
  ⟨232, 200, 4, 8, 42⟩,
  ⟨232, 224, 0, 10, 40⟩,
  ⟨232, 232, 0, 10, 40⟩]

theorem erdos1011PriceS8L5Range231Keys : erdos1011PriceS8L5Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range231Domain 231 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 233) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range231Keys erdos1011PriceS8L5Range231Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range231
