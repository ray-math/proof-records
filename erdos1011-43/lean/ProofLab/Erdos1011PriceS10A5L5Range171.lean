import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range171Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range171Table : List Erdos1011PriceWitness := [
  ⟨171, 1, 10, 8, 50⟩,
  ⟨171, 2, 10, 8, 50⟩,
  ⟨171, 8, 10, 6, 48⟩,
  ⟨171, 9, 10, 8, 80⟩,
  ⟨171, 10, 10, 8, 80⟩,
  ⟨171, 32, 10, 10, 50⟩,
  ⟨171, 33, 8, 10, 80⟩,
  ⟨171, 34, 8, 10, 80⟩,
  ⟨171, 40, 10, 10, 80⟩,
  ⟨171, 41, 8, 10, 90⟩,
  ⟨171, 42, 8, 10, 90⟩,
  ⟨171, 128, 10, 10, 50⟩,
  ⟨171, 129, 8, 10, 80⟩,
  ⟨171, 130, 8, 10, 80⟩,
  ⟨171, 136, 10, 10, 80⟩,
  ⟨171, 137, 8, 10, 90⟩,
  ⟨171, 138, 8, 10, 90⟩,
  ⟨171, 160, 8, 10, 72⟩,
  ⟨171, 161, 6, 10, 80⟩,
  ⟨171, 162, 6, 10, 80⟩,
  ⟨171, 168, 8, 10, 82⟩,
  ⟨171, 169, 8, 10, 74⟩,
  ⟨171, 170, 8, 10, 74⟩,
  ⟨172, 4, 10, 10, 40⟩,
  ⟨172, 8, 10, 10, 40⟩,
  ⟨172, 32, 10, 10, 40⟩,
  ⟨172, 36, 10, 10, 60⟩,
  ⟨172, 40, 10, 10, 60⟩,
  ⟨172, 128, 10, 10, 40⟩,
  ⟨172, 132, 10, 10, 60⟩,
  ⟨172, 136, 10, 10, 60⟩,
  ⟨172, 160, 8, 10, 60⟩,
  ⟨172, 164, 8, 10, 58⟩,
  ⟨172, 168, 8, 10, 58⟩,
  ⟨173, 1, 10, 6, 48⟩,
  ⟨173, 4, 10, 8, 50⟩,
  ⟨173, 5, 10, 8, 80⟩,
  ⟨173, 8, 10, 8, 50⟩,
  ⟨173, 9, 10, 8, 80⟩,
  ⟨173, 32, 10, 10, 50⟩,
  ⟨173, 33, 10, 10, 80⟩,
  ⟨173, 36, 8, 10, 80⟩,
  ⟨173, 37, 8, 10, 90⟩,
  ⟨173, 40, 8, 10, 80⟩,
  ⟨173, 41, 8, 10, 90⟩,
  ⟨173, 128, 10, 10, 50⟩,
  ⟨173, 129, 10, 10, 80⟩,
  ⟨173, 132, 8, 10, 80⟩,
  ⟨173, 133, 8, 10, 90⟩,
  ⟨173, 136, 8, 10, 80⟩,
  ⟨173, 137, 8, 10, 90⟩,
  ⟨173, 160, 8, 10, 72⟩,
  ⟨173, 161, 8, 10, 82⟩,
  ⟨173, 164, 6, 10, 80⟩,
  ⟨173, 165, 8, 10, 74⟩,
  ⟨173, 168, 6, 10, 80⟩,
  ⟨173, 169, 8, 10, 74⟩,
  ⟨174, 2, 10, 8, 50⟩,
  ⟨174, 4, 10, 10, 50⟩,
  ⟨174, 8, 10, 8, 50⟩,
  ⟨174, 10, 8, 10, 80⟩,
  ⟨174, 32, 10, 10, 50⟩,
  ⟨174, 34, 8, 10, 78⟩,
  ⟨174, 36, 8, 10, 76⟩,
  ⟨174, 40, 8, 10, 78⟩,
  ⟨174, 42, 8, 10, 86⟩,
  ⟨174, 128, 10, 10, 50⟩,
  ⟨174, 130, 8, 10, 78⟩,
  ⟨174, 132, 8, 10, 76⟩,
  ⟨174, 136, 8, 10, 78⟩,
  ⟨174, 138, 8, 10, 86⟩,
  ⟨174, 160, 8, 10, 76⟩,
  ⟨174, 162, 8, 10, 84⟩,
  ⟨174, 164, 8, 10, 82⟩,
  ⟨174, 168, 8, 10, 84⟩,
  ⟨174, 170, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range171Keys : erdos1011PriceS10A5L5Range171Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range171Domain 171 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range171Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range171Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range171 {R J : Nat}
    (hR : 171 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range171Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range171Keys erdos1011PriceS10A5L5Range171Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range171
