import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range46Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range46Table : List Erdos1011PriceWitness := [
  ⟨46, 2, 10, 10, 40⟩,
  ⟨46, 4, 10, 10, 40⟩,
  ⟨46, 8, 10, 10, 40⟩,
  ⟨46, 10, 10, 10, 60⟩,
  ⟨46, 32, 10, 10, 40⟩,
  ⟨46, 34, 10, 10, 60⟩,
  ⟨46, 36, 10, 10, 60⟩,
  ⟨46, 40, 10, 10, 60⟩,
  ⟨46, 42, 10, 10, 60⟩,
  ⟨47, 1, 10, 8, 50⟩,
  ⟨47, 2, 10, 10, 50⟩,
  ⟨47, 4, 10, 10, 50⟩,
  ⟨47, 5, 10, 10, 80⟩,
  ⟨47, 8, 10, 8, 50⟩,
  ⟨47, 9, 10, 10, 80⟩,
  ⟨47, 10, 10, 10, 80⟩,
  ⟨47, 32, 10, 10, 50⟩,
  ⟨47, 33, 10, 10, 80⟩,
  ⟨47, 34, 10, 10, 80⟩,
  ⟨47, 36, 10, 10, 80⟩,
  ⟨47, 37, 8, 10, 90⟩,
  ⟨47, 40, 10, 10, 80⟩,
  ⟨47, 41, 10, 10, 90⟩,
  ⟨47, 42, 8, 10, 90⟩,
  ⟨48, 16, 10, 10, 20⟩,
  ⟨48, 32, 10, 10, 20⟩,
  ⟨48, 48, 0, 10, 20⟩,
  ⟨49, 1, 10, 10, 30⟩,
  ⟨49, 16, 10, 10, 30⟩,
  ⟨49, 32, 10, 10, 30⟩,
  ⟨49, 33, 10, 10, 40⟩,
  ⟨49, 48, 10, 10, 40⟩,
  ⟨50, 2, 10, 10, 30⟩,
  ⟨50, 16, 10, 10, 30⟩,
  ⟨50, 18, 10, 10, 40⟩,
  ⟨50, 32, 10, 10, 30⟩,
  ⟨50, 34, 10, 10, 40⟩,
  ⟨50, 48, 10, 10, 40⟩,
  ⟨50, 50, 0, 10, 30⟩,
  ⟨51, 1, 10, 10, 40⟩,
  ⟨51, 2, 10, 10, 40⟩,
  ⟨51, 16, 10, 10, 40⟩,
  ⟨51, 18, 10, 10, 60⟩,
  ⟨51, 32, 10, 10, 40⟩,
  ⟨51, 33, 10, 10, 60⟩,
  ⟨51, 34, 10, 10, 60⟩,
  ⟨51, 48, 10, 10, 60⟩,
  ⟨51, 50, 10, 10, 60⟩,
  ⟨52, 4, 10, 10, 30⟩,
  ⟨52, 16, 10, 10, 30⟩,
  ⟨52, 20, 10, 10, 40⟩,
  ⟨52, 32, 10, 10, 30⟩,
  ⟨52, 36, 10, 10, 40⟩,
  ⟨52, 48, 10, 10, 40⟩,
  ⟨52, 52, 0, 10, 30⟩,
  ⟨53, 1, 10, 10, 40⟩,
  ⟨53, 4, 10, 8, 40⟩,
  ⟨53, 5, 10, 10, 60⟩,
  ⟨53, 16, 10, 10, 40⟩,
  ⟨53, 20, 10, 10, 60⟩,
  ⟨53, 32, 10, 10, 40⟩,
  ⟨53, 33, 10, 10, 60⟩,
  ⟨53, 36, 10, 10, 60⟩,
  ⟨53, 37, 10, 10, 60⟩,
  ⟨53, 48, 10, 10, 60⟩,
  ⟨53, 52, 10, 10, 60⟩,
  ⟨54, 2, 10, 10, 40⟩,
  ⟨54, 4, 10, 10, 40⟩,
  ⟨54, 16, 10, 8, 40⟩,
  ⟨54, 18, 10, 10, 60⟩,
  ⟨54, 20, 10, 10, 60⟩,
  ⟨54, 32, 10, 10, 40⟩,
  ⟨54, 34, 10, 10, 60⟩,
  ⟨54, 36, 10, 10, 60⟩,
  ⟨54, 48, 10, 10, 60⟩,
  ⟨54, 50, 10, 10, 60⟩,
  ⟨54, 52, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range46Keys : erdos1011PriceS10A5L5Range46Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range46Domain 46 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range46Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range46Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range46 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 55) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range46Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range46Keys erdos1011PriceS10A5L5Range46Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range46
