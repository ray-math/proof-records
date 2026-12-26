import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange811Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange811Table : List Erdos1011PriceWitness := [
  ⟨811, 1, 8, 6, 54⟩,
  ⟨811, 2, 8, 6, 54⟩,
  ⟨811, 8, 8, 4, 52⟩,
  ⟨811, 9, 8, 6, 86⟩,
  ⟨811, 10, 8, 6, 86⟩,
  ⟨811, 32, 8, 8, 54⟩,
  ⟨811, 33, 8, 8, 88⟩,
  ⟨811, 34, 8, 8, 88⟩,
  ⟨811, 40, 8, 8, 86⟩,
  ⟨811, 41, 8, 8, 106⟩,
  ⟨811, 42, 8, 8, 106⟩,
  ⟨811, 256, 8, 8, 54⟩,
  ⟨811, 257, 8, 8, 88⟩,
  ⟨811, 258, 8, 8, 88⟩,
  ⟨811, 264, 8, 8, 86⟩,
  ⟨811, 265, 8, 8, 106⟩,
  ⟨811, 266, 8, 8, 106⟩,
  ⟨811, 288, 6, 10, 86⟩,
  ⟨811, 289, 6, 10, 102⟩,
  ⟨811, 290, 6, 10, 102⟩,
  ⟨811, 296, 6, 10, 102⟩,
  ⟨811, 297, 6, 10, 108⟩,
  ⟨811, 298, 6, 10, 108⟩,
  ⟨811, 512, 8, 8, 54⟩,
  ⟨811, 513, 8, 8, 88⟩,
  ⟨811, 514, 8, 8, 88⟩,
  ⟨811, 520, 8, 8, 86⟩,
  ⟨811, 521, 8, 8, 106⟩,
  ⟨811, 522, 8, 8, 106⟩,
  ⟨811, 544, 6, 10, 86⟩,
  ⟨811, 545, 6, 10, 102⟩,
  ⟨811, 546, 6, 10, 102⟩,
  ⟨811, 552, 6, 10, 102⟩,
  ⟨811, 553, 6, 10, 108⟩,
  ⟨811, 554, 6, 10, 108⟩,
  ⟨811, 768, 6, 10, 86⟩,
  ⟨811, 769, 6, 10, 102⟩,
  ⟨811, 770, 6, 10, 102⟩,
  ⟨811, 776, 6, 10, 102⟩,
  ⟨811, 777, 6, 10, 108⟩,
  ⟨811, 778, 6, 10, 108⟩,
  ⟨811, 800, 4, 12, 94⟩,
  ⟨811, 801, 4, 12, 92⟩,
  ⟨811, 802, 4, 12, 92⟩,
  ⟨811, 808, 4, 12, 100⟩,
  ⟨811, 809, 4, 12, 90⟩,
  ⟨811, 810, 4, 12, 90⟩,
  ⟨812, 4, 8, 8, 46⟩,
  ⟨812, 8, 8, 8, 46⟩,
  ⟨812, 32, 8, 8, 46⟩,
  ⟨812, 36, 8, 10, 72⟩,
  ⟨812, 40, 8, 10, 72⟩,
  ⟨812, 256, 8, 8, 46⟩,
  ⟨812, 260, 8, 10, 72⟩,
  ⟨812, 264, 8, 10, 72⟩,
  ⟨812, 288, 8, 10, 72⟩,
  ⟨812, 292, 8, 10, 86⟩,
  ⟨812, 296, 8, 10, 86⟩,
  ⟨812, 512, 8, 8, 46⟩,
  ⟨812, 516, 8, 10, 72⟩,
  ⟨812, 520, 8, 10, 72⟩,
  ⟨812, 544, 8, 10, 72⟩,
  ⟨812, 548, 8, 10, 86⟩,
  ⟨812, 552, 8, 10, 86⟩,
  ⟨812, 768, 8, 10, 72⟩,
  ⟨812, 772, 8, 10, 86⟩,
  ⟨812, 776, 8, 10, 86⟩,
  ⟨812, 800, 6, 12, 80⟩,
  ⟨812, 804, 6, 12, 76⟩,
  ⟨812, 808, 6, 12, 76⟩]

theorem erdos1011PriceS10A6L5StarRange811Keys : erdos1011PriceS10A6L5StarRange811Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange811Domain 811 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange811Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange811Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange811 {R J : Nat}
    (hR : 811 ≤ R ∧ R < 813) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange811Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange811Keys erdos1011PriceS10A6L5StarRange811Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange811
