import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange603Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange603Table : List Erdos1011PriceWitness := [
  ⟨603, 1, 8, 8, 56⟩,
  ⟨603, 2, 8, 6, 56⟩,
  ⟨603, 8, 8, 6, 56⟩,
  ⟨603, 9, 8, 8, 90⟩,
  ⟨603, 10, 8, 8, 90⟩,
  ⟨603, 16, 8, 8, 56⟩,
  ⟨603, 18, 8, 8, 90⟩,
  ⟨603, 64, 8, 8, 56⟩,
  ⟨603, 65, 8, 10, 90⟩,
  ⟨603, 66, 8, 8, 90⟩,
  ⟨603, 72, 8, 8, 90⟩,
  ⟨603, 73, 8, 10, 110⟩,
  ⟨603, 74, 8, 10, 110⟩,
  ⟨603, 80, 8, 10, 90⟩,
  ⟨603, 82, 8, 10, 110⟩,
  ⟨603, 512, 8, 8, 56⟩,
  ⟨603, 513, 8, 10, 90⟩,
  ⟨603, 514, 8, 8, 90⟩,
  ⟨603, 520, 8, 8, 90⟩,
  ⟨603, 521, 8, 10, 110⟩,
  ⟨603, 522, 8, 10, 110⟩,
  ⟨603, 528, 8, 10, 90⟩,
  ⟨603, 530, 8, 10, 110⟩,
  ⟨603, 576, 8, 10, 90⟩,
  ⟨603, 577, 6, 12, 106⟩,
  ⟨603, 578, 8, 10, 110⟩,
  ⟨603, 584, 8, 10, 110⟩,
  ⟨603, 585, 6, 12, 110⟩,
  ⟨603, 586, 8, 12, 116⟩,
  ⟨603, 592, 6, 12, 106⟩,
  ⟨603, 594, 6, 12, 110⟩,
  ⟨604, 4, 10, 8, 50⟩,
  ⟨604, 8, 10, 10, 50⟩,
  ⟨604, 16, 10, 8, 50⟩,
  ⟨604, 20, 8, 10, 80⟩,
  ⟨604, 64, 10, 10, 50⟩,
  ⟨604, 68, 8, 10, 80⟩,
  ⟨604, 72, 8, 10, 80⟩,
  ⟨604, 80, 8, 10, 80⟩,
  ⟨604, 84, 8, 10, 92⟩,
  ⟨604, 512, 10, 10, 50⟩,
  ⟨604, 516, 8, 10, 80⟩,
  ⟨604, 520, 8, 10, 80⟩,
  ⟨604, 528, 8, 10, 80⟩,
  ⟨604, 532, 8, 10, 92⟩,
  ⟨604, 576, 8, 10, 80⟩,
  ⟨604, 580, 8, 12, 90⟩,
  ⟨604, 584, 8, 12, 88⟩,
  ⟨604, 592, 8, 12, 90⟩,
  ⟨604, 596, 8, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange603Keys : erdos1011PriceS10A6L5StarRange603Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange603Domain 603 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange603Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange603Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange603 {R J : Nat}
    (hR : 603 ≤ R ∧ R < 605) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange603Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange603Keys erdos1011PriceS10A6L5StarRange603Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange603
