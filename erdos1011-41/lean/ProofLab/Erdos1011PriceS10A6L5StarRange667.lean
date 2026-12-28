import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange667Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange667Table : List Erdos1011PriceWitness := [
  ⟨667, 1, 8, 8, 56⟩,
  ⟨667, 2, 8, 6, 56⟩,
  ⟨667, 8, 8, 6, 56⟩,
  ⟨667, 9, 8, 8, 90⟩,
  ⟨667, 10, 8, 8, 90⟩,
  ⟨667, 16, 8, 8, 56⟩,
  ⟨667, 18, 8, 8, 90⟩,
  ⟨667, 128, 8, 8, 56⟩,
  ⟨667, 129, 8, 10, 90⟩,
  ⟨667, 130, 8, 8, 90⟩,
  ⟨667, 136, 8, 8, 90⟩,
  ⟨667, 137, 8, 10, 110⟩,
  ⟨667, 138, 8, 10, 110⟩,
  ⟨667, 144, 8, 10, 90⟩,
  ⟨667, 146, 8, 10, 110⟩,
  ⟨667, 512, 8, 8, 56⟩,
  ⟨667, 513, 8, 10, 90⟩,
  ⟨667, 514, 8, 8, 90⟩,
  ⟨667, 520, 8, 8, 90⟩,
  ⟨667, 521, 8, 10, 110⟩,
  ⟨667, 522, 8, 10, 110⟩,
  ⟨667, 528, 8, 10, 90⟩,
  ⟨667, 530, 8, 10, 110⟩,
  ⟨667, 640, 8, 10, 90⟩,
  ⟨667, 641, 6, 12, 106⟩,
  ⟨667, 642, 8, 10, 110⟩,
  ⟨667, 648, 8, 10, 110⟩,
  ⟨667, 649, 6, 12, 110⟩,
  ⟨667, 650, 8, 12, 116⟩,
  ⟨667, 656, 6, 12, 106⟩,
  ⟨667, 658, 6, 12, 110⟩,
  ⟨668, 4, 10, 8, 50⟩,
  ⟨668, 8, 10, 10, 50⟩,
  ⟨668, 16, 10, 8, 50⟩,
  ⟨668, 20, 8, 10, 80⟩,
  ⟨668, 128, 10, 10, 50⟩,
  ⟨668, 132, 8, 10, 80⟩,
  ⟨668, 136, 8, 10, 80⟩,
  ⟨668, 144, 8, 10, 80⟩,
  ⟨668, 148, 8, 10, 92⟩,
  ⟨668, 512, 10, 10, 50⟩,
  ⟨668, 516, 8, 10, 80⟩,
  ⟨668, 520, 8, 10, 80⟩,
  ⟨668, 528, 8, 10, 80⟩,
  ⟨668, 532, 8, 10, 92⟩,
  ⟨668, 640, 8, 10, 80⟩,
  ⟨668, 644, 8, 12, 90⟩,
  ⟨668, 648, 8, 12, 88⟩,
  ⟨668, 656, 8, 12, 90⟩,
  ⟨668, 660, 8, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange667Keys : erdos1011PriceS10A6L5StarRange667Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange667Domain 667 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange667Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange667Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange667 {R J : Nat}
    (hR : 667 ≤ R ∧ R < 669) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange667Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange667Keys erdos1011PriceS10A6L5StarRange667Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange667
