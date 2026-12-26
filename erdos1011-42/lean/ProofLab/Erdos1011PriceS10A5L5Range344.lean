import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range344Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range344Table : List Erdos1011PriceWitness := [
  ⟨344, 8, 10, 10, 40⟩,
  ⟨344, 16, 10, 10, 40⟩,
  ⟨344, 64, 10, 10, 40⟩,
  ⟨344, 72, 10, 10, 60⟩,
  ⟨344, 80, 10, 10, 60⟩,
  ⟨344, 256, 10, 10, 40⟩,
  ⟨344, 264, 10, 10, 60⟩,
  ⟨344, 272, 10, 10, 60⟩,
  ⟨344, 320, 8, 10, 60⟩,
  ⟨344, 328, 8, 10, 58⟩,
  ⟨344, 336, 8, 10, 58⟩,
  ⟨345, 1, 10, 8, 50⟩,
  ⟨345, 8, 10, 8, 50⟩,
  ⟨345, 9, 8, 10, 80⟩,
  ⟨345, 16, 10, 10, 50⟩,
  ⟨345, 64, 10, 10, 50⟩,
  ⟨345, 65, 8, 10, 78⟩,
  ⟨345, 72, 8, 10, 78⟩,
  ⟨345, 73, 8, 10, 86⟩,
  ⟨345, 80, 8, 10, 76⟩,
  ⟨345, 256, 10, 10, 50⟩,
  ⟨345, 257, 8, 10, 78⟩,
  ⟨345, 264, 8, 10, 78⟩,
  ⟨345, 265, 8, 10, 86⟩,
  ⟨345, 272, 8, 10, 76⟩,
  ⟨345, 320, 8, 10, 76⟩,
  ⟨345, 321, 8, 10, 84⟩,
  ⟨345, 328, 8, 10, 84⟩,
  ⟨345, 329, 8, 10, 76⟩,
  ⟨345, 336, 8, 10, 82⟩,
  ⟨346, 2, 10, 6, 48⟩,
  ⟨346, 8, 10, 8, 50⟩,
  ⟨346, 10, 10, 8, 80⟩,
  ⟨346, 16, 10, 8, 50⟩,
  ⟨346, 18, 10, 8, 80⟩,
  ⟨346, 64, 10, 10, 50⟩,
  ⟨346, 66, 10, 10, 80⟩,
  ⟨346, 72, 8, 10, 80⟩,
  ⟨346, 74, 8, 10, 90⟩,
  ⟨346, 80, 8, 10, 80⟩,
  ⟨346, 82, 8, 10, 90⟩,
  ⟨346, 256, 10, 10, 50⟩,
  ⟨346, 258, 10, 10, 80⟩,
  ⟨346, 264, 8, 10, 80⟩,
  ⟨346, 266, 8, 10, 90⟩,
  ⟨346, 272, 8, 10, 80⟩,
  ⟨346, 274, 8, 10, 90⟩,
  ⟨346, 320, 8, 10, 72⟩,
  ⟨346, 322, 8, 10, 82⟩,
  ⟨346, 328, 6, 10, 80⟩,
  ⟨346, 330, 8, 10, 74⟩,
  ⟨346, 336, 6, 10, 80⟩,
  ⟨346, 338, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range344Keys : erdos1011PriceS10A5L5Range344Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range344Domain 344 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range344Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range344Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range344 {R J : Nat}
    (hR : 344 ≤ R ∧ R < 347) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range344Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range344Keys erdos1011PriceS10A5L5Range344Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range344
