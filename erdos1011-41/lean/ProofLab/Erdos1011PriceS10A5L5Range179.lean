import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range179Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 10, 10, 50⟩,
  ⟨179, 2, 10, 8, 50⟩,
  ⟨179, 16, 10, 8, 50⟩,
  ⟨179, 18, 8, 10, 80⟩,
  ⟨179, 32, 10, 10, 50⟩,
  ⟨179, 33, 8, 10, 76⟩,
  ⟨179, 34, 8, 10, 78⟩,
  ⟨179, 48, 8, 10, 78⟩,
  ⟨179, 50, 8, 10, 86⟩,
  ⟨179, 128, 10, 10, 50⟩,
  ⟨179, 129, 8, 10, 76⟩,
  ⟨179, 130, 8, 10, 78⟩,
  ⟨179, 144, 8, 10, 78⟩,
  ⟨179, 146, 8, 10, 86⟩,
  ⟨179, 160, 8, 10, 76⟩,
  ⟨179, 161, 8, 10, 82⟩,
  ⟨179, 162, 8, 10, 84⟩,
  ⟨179, 176, 8, 10, 84⟩,
  ⟨179, 178, 8, 10, 76⟩,
  ⟨180, 4, 10, 8, 40⟩,
  ⟨180, 16, 10, 8, 40⟩,
  ⟨180, 20, 10, 10, 60⟩,
  ⟨180, 32, 10, 10, 40⟩,
  ⟨180, 36, 10, 10, 60⟩,
  ⟨180, 48, 10, 10, 60⟩,
  ⟨180, 52, 10, 10, 60⟩,
  ⟨180, 128, 10, 10, 40⟩,
  ⟨180, 132, 10, 10, 60⟩,
  ⟨180, 144, 10, 10, 60⟩,
  ⟨180, 148, 10, 10, 60⟩,
  ⟨180, 160, 8, 10, 56⟩,
  ⟨180, 164, 8, 10, 56⟩,
  ⟨180, 176, 8, 10, 56⟩,
  ⟨180, 180, 0, 10, 40⟩,
  ⟨181, 1, 10, 8, 50⟩,
  ⟨181, 4, 10, 6, 48⟩,
  ⟨181, 5, 10, 8, 80⟩,
  ⟨181, 16, 10, 8, 50⟩,
  ⟨181, 20, 10, 8, 80⟩,
  ⟨181, 32, 10, 10, 50⟩,
  ⟨181, 33, 8, 10, 80⟩,
  ⟨181, 36, 10, 10, 80⟩,
  ⟨181, 37, 8, 10, 90⟩,
  ⟨181, 48, 8, 10, 80⟩,
  ⟨181, 52, 8, 10, 90⟩,
  ⟨181, 128, 10, 10, 50⟩,
  ⟨181, 129, 8, 10, 80⟩,
  ⟨181, 132, 10, 10, 80⟩,
  ⟨181, 133, 8, 10, 90⟩,
  ⟨181, 144, 8, 10, 80⟩,
  ⟨181, 148, 8, 10, 90⟩,
  ⟨181, 160, 8, 10, 72⟩,
  ⟨181, 161, 6, 10, 80⟩,
  ⟨181, 164, 8, 10, 82⟩,
  ⟨181, 165, 8, 10, 74⟩,
  ⟨181, 176, 6, 10, 80⟩,
  ⟨181, 180, 8, 10, 74⟩,
  ⟨182, 2, 10, 8, 50⟩,
  ⟨182, 4, 10, 8, 50⟩,
  ⟨182, 16, 10, 6, 48⟩,
  ⟨182, 18, 10, 8, 80⟩,
  ⟨182, 20, 10, 8, 80⟩,
  ⟨182, 32, 10, 10, 50⟩,
  ⟨182, 34, 8, 10, 80⟩,
  ⟨182, 36, 8, 10, 80⟩,
  ⟨182, 48, 10, 10, 80⟩,
  ⟨182, 50, 8, 10, 90⟩,
  ⟨182, 52, 8, 10, 90⟩,
  ⟨182, 128, 10, 10, 50⟩,
  ⟨182, 130, 8, 10, 80⟩,
  ⟨182, 132, 8, 10, 80⟩,
  ⟨182, 144, 10, 10, 80⟩,
  ⟨182, 146, 8, 10, 90⟩,
  ⟨182, 148, 8, 10, 90⟩,
  ⟨182, 160, 8, 10, 72⟩,
  ⟨182, 162, 6, 10, 80⟩,
  ⟨182, 164, 6, 10, 80⟩,
  ⟨182, 176, 8, 10, 82⟩,
  ⟨182, 178, 8, 10, 74⟩,
  ⟨182, 180, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range179Keys : erdos1011PriceS10A5L5Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range179Domain 179 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range179Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range179Keys erdos1011PriceS10A5L5Range179Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range179
