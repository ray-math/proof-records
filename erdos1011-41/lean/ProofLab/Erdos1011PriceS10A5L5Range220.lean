import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range220Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range220Table : List Erdos1011PriceWitness := [
  ⟨220, 4, 10, 8, 50⟩,
  ⟨220, 8, 10, 10, 50⟩,
  ⟨220, 16, 10, 8, 50⟩,
  ⟨220, 20, 8, 10, 80⟩,
  ⟨220, 64, 10, 10, 50⟩,
  ⟨220, 68, 8, 10, 78⟩,
  ⟨220, 72, 8, 10, 76⟩,
  ⟨220, 80, 8, 10, 78⟩,
  ⟨220, 84, 8, 10, 86⟩,
  ⟨220, 128, 10, 10, 50⟩,
  ⟨220, 132, 8, 10, 78⟩,
  ⟨220, 136, 8, 10, 76⟩,
  ⟨220, 144, 8, 10, 78⟩,
  ⟨220, 148, 8, 10, 86⟩,
  ⟨220, 192, 8, 10, 76⟩,
  ⟨220, 196, 8, 10, 84⟩,
  ⟨220, 200, 8, 10, 82⟩,
  ⟨220, 208, 8, 10, 84⟩,
  ⟨220, 212, 8, 10, 76⟩,
  ⟨221, 1, 8, 6, 56⟩,
  ⟨221, 4, 8, 6, 56⟩,
  ⟨221, 5, 8, 8, 90⟩,
  ⟨221, 8, 8, 8, 56⟩,
  ⟨221, 9, 8, 8, 90⟩,
  ⟨221, 16, 8, 8, 56⟩,
  ⟨221, 20, 8, 8, 90⟩,
  ⟨221, 64, 8, 8, 56⟩,
  ⟨221, 65, 8, 8, 90⟩,
  ⟨221, 68, 8, 8, 90⟩,
  ⟨221, 69, 8, 10, 108⟩,
  ⟨221, 72, 8, 10, 88⟩,
  ⟨221, 73, 8, 10, 106⟩,
  ⟨221, 80, 8, 10, 88⟩,
  ⟨221, 84, 8, 10, 106⟩,
  ⟨221, 128, 8, 8, 56⟩,
  ⟨221, 129, 8, 8, 90⟩,
  ⟨221, 132, 8, 8, 90⟩,
  ⟨221, 133, 8, 10, 108⟩,
  ⟨221, 136, 8, 10, 88⟩,
  ⟨221, 137, 8, 10, 106⟩,
  ⟨221, 144, 8, 10, 88⟩,
  ⟨221, 148, 8, 10, 106⟩,
  ⟨221, 192, 8, 10, 88⟩,
  ⟨221, 193, 8, 10, 106⟩,
  ⟨221, 196, 8, 10, 106⟩,
  ⟨221, 197, 8, 10, 108⟩,
  ⟨221, 200, 6, 10, 100⟩,
  ⟨221, 201, 6, 10, 102⟩,
  ⟨221, 208, 6, 10, 100⟩,
  ⟨221, 212, 6, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range220Keys : erdos1011PriceS10A5L5Range220Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range220Domain 220 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range220Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range220Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range220 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 222) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range220Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range220Keys erdos1011PriceS10A5L5Range220Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range220
