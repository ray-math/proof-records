import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range206Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 10, 8, 50⟩,
  ⟨206, 4, 10, 10, 50⟩,
  ⟨206, 8, 10, 8, 50⟩,
  ⟨206, 10, 8, 10, 80⟩,
  ⟨206, 64, 10, 10, 50⟩,
  ⟨206, 66, 8, 10, 78⟩,
  ⟨206, 68, 8, 10, 76⟩,
  ⟨206, 72, 8, 10, 78⟩,
  ⟨206, 74, 8, 10, 86⟩,
  ⟨206, 128, 10, 10, 50⟩,
  ⟨206, 130, 8, 10, 78⟩,
  ⟨206, 132, 8, 10, 76⟩,
  ⟨206, 136, 8, 10, 78⟩,
  ⟨206, 138, 8, 10, 86⟩,
  ⟨206, 192, 8, 10, 76⟩,
  ⟨206, 194, 8, 10, 84⟩,
  ⟨206, 196, 8, 10, 82⟩,
  ⟨206, 200, 8, 10, 84⟩,
  ⟨206, 202, 8, 10, 76⟩,
  ⟨207, 1, 8, 6, 56⟩,
  ⟨207, 2, 8, 8, 56⟩,
  ⟨207, 4, 8, 8, 56⟩,
  ⟨207, 5, 8, 8, 90⟩,
  ⟨207, 8, 8, 6, 56⟩,
  ⟨207, 9, 8, 8, 90⟩,
  ⟨207, 10, 8, 8, 90⟩,
  ⟨207, 64, 8, 8, 56⟩,
  ⟨207, 65, 8, 8, 90⟩,
  ⟨207, 66, 8, 10, 88⟩,
  ⟨207, 68, 8, 10, 88⟩,
  ⟨207, 69, 8, 10, 106⟩,
  ⟨207, 72, 8, 8, 90⟩,
  ⟨207, 73, 8, 10, 108⟩,
  ⟨207, 74, 8, 10, 106⟩,
  ⟨207, 128, 8, 8, 56⟩,
  ⟨207, 129, 8, 8, 90⟩,
  ⟨207, 130, 8, 10, 88⟩,
  ⟨207, 132, 8, 10, 88⟩,
  ⟨207, 133, 8, 10, 106⟩,
  ⟨207, 136, 8, 8, 90⟩,
  ⟨207, 137, 8, 10, 108⟩,
  ⟨207, 138, 8, 10, 106⟩,
  ⟨207, 192, 8, 10, 88⟩,
  ⟨207, 193, 8, 10, 106⟩,
  ⟨207, 194, 6, 10, 100⟩,
  ⟨207, 196, 6, 10, 100⟩,
  ⟨207, 197, 6, 10, 102⟩,
  ⟨207, 200, 8, 10, 106⟩,
  ⟨207, 201, 8, 10, 108⟩,
  ⟨207, 202, 6, 10, 102⟩,
  ⟨208, 16, 10, 10, 30⟩,
  ⟨208, 64, 10, 10, 30⟩,
  ⟨208, 80, 10, 10, 40⟩,
  ⟨208, 128, 10, 10, 30⟩,
  ⟨208, 144, 10, 10, 40⟩,
  ⟨208, 192, 8, 10, 40⟩,
  ⟨208, 208, 0, 10, 30⟩,
  ⟨209, 1, 10, 10, 40⟩,
  ⟨209, 16, 10, 10, 40⟩,
  ⟨209, 64, 10, 10, 40⟩,
  ⟨209, 65, 10, 10, 60⟩,
  ⟨209, 80, 10, 10, 60⟩,
  ⟨209, 128, 10, 10, 40⟩,
  ⟨209, 129, 10, 10, 60⟩,
  ⟨209, 144, 10, 10, 60⟩,
  ⟨209, 192, 8, 10, 60⟩,
  ⟨209, 193, 8, 10, 58⟩,
  ⟨209, 208, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range206Keys : erdos1011PriceS10A5L5Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range206Domain 206 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range206Keys erdos1011PriceS10A5L5Range206Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range206
