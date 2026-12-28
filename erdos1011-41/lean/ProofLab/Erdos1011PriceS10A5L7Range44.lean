import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range44Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range44Table : List Erdos1011PriceWitness := [
  ⟨44, 4, 10, 10, 30⟩,
  ⟨44, 8, 10, 10, 30⟩,
  ⟨44, 32, 10, 10, 30⟩,
  ⟨44, 36, 10, 10, 40⟩,
  ⟨44, 40, 10, 10, 40⟩,
  ⟨45, 1, 10, 8, 40⟩,
  ⟨45, 4, 10, 10, 40⟩,
  ⟨45, 5, 10, 10, 60⟩,
  ⟨45, 8, 10, 10, 40⟩,
  ⟨45, 9, 10, 10, 60⟩,
  ⟨45, 32, 10, 8, 40⟩,
  ⟨45, 33, 10, 10, 60⟩,
  ⟨45, 36, 10, 10, 60⟩,
  ⟨45, 37, 10, 10, 60⟩,
  ⟨45, 40, 10, 10, 60⟩,
  ⟨45, 41, 10, 10, 60⟩,
  ⟨46, 2, 10, 10, 40⟩,
  ⟨46, 4, 10, 10, 40⟩,
  ⟨46, 8, 10, 10, 40⟩,
  ⟨46, 10, 10, 10, 60⟩,
  ⟨46, 32, 10, 8, 40⟩,
  ⟨46, 34, 10, 10, 60⟩,
  ⟨46, 36, 10, 10, 60⟩,
  ⟨46, 40, 10, 10, 60⟩,
  ⟨46, 42, 10, 10, 60⟩,
  ⟨47, 1, 10, 8, 50⟩,
  ⟨47, 2, 10, 10, 50⟩,
  ⟨47, 4, 10, 10, 50⟩,
  ⟨47, 5, 8, 10, 80⟩,
  ⟨47, 8, 10, 8, 50⟩,
  ⟨47, 9, 10, 10, 80⟩,
  ⟨47, 10, 8, 10, 80⟩,
  ⟨47, 32, 10, 6, 48⟩,
  ⟨47, 33, 10, 8, 80⟩,
  ⟨47, 34, 10, 10, 80⟩,
  ⟨47, 36, 10, 10, 80⟩,
  ⟨47, 37, 8, 10, 90⟩,
  ⟨47, 40, 10, 8, 80⟩,
  ⟨47, 41, 10, 10, 90⟩,
  ⟨47, 42, 8, 10, 90⟩,
  ⟨48, 16, 10, 10, 20⟩,
  ⟨48, 32, 10, 10, 20⟩,
  ⟨49, 1, 10, 10, 30⟩,
  ⟨49, 16, 10, 10, 30⟩,
  ⟨49, 17, 10, 10, 40⟩,
  ⟨49, 32, 10, 10, 30⟩,
  ⟨49, 33, 10, 10, 40⟩,
  ⟨50, 2, 10, 10, 30⟩,
  ⟨50, 16, 10, 10, 30⟩,
  ⟨50, 18, 10, 10, 40⟩,
  ⟨50, 32, 10, 10, 30⟩,
  ⟨50, 34, 10, 10, 40⟩,
  ⟨51, 1, 10, 10, 40⟩,
  ⟨51, 2, 10, 10, 40⟩,
  ⟨51, 16, 10, 10, 40⟩,
  ⟨51, 17, 10, 10, 60⟩,
  ⟨51, 18, 8, 10, 60⟩,
  ⟨51, 32, 10, 10, 40⟩,
  ⟨51, 33, 10, 10, 60⟩,
  ⟨51, 34, 10, 10, 60⟩,
  ⟨52, 4, 10, 10, 30⟩,
  ⟨52, 16, 10, 10, 30⟩,
  ⟨52, 20, 10, 10, 40⟩,
  ⟨52, 32, 10, 10, 30⟩,
  ⟨52, 36, 10, 10, 40⟩,
  ⟨53, 1, 10, 8, 40⟩,
  ⟨53, 4, 10, 8, 40⟩,
  ⟨53, 5, 10, 10, 60⟩,
  ⟨53, 16, 10, 10, 40⟩,
  ⟨53, 17, 10, 10, 60⟩,
  ⟨53, 20, 10, 10, 60⟩,
  ⟨53, 21, 10, 10, 60⟩,
  ⟨53, 32, 10, 10, 40⟩,
  ⟨53, 33, 10, 10, 60⟩,
  ⟨53, 36, 10, 10, 60⟩,
  ⟨53, 37, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L7Range44Keys : erdos1011PriceS10A5L7Range44Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range44Domain 44 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range44Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range44Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range44 {R J : Nat}
    (hR : 44 ≤ R ∧ R < 54) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range44Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range44Keys erdos1011PriceS10A5L7Range44Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range44
