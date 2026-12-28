import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange811Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange811Table : List Erdos1011PriceWitness := [
  ⟨811, 1, 8, 6, 52⟩,
  ⟨811, 2, 8, 6, 52⟩,
  ⟨811, 8, 8, 4, 50⟩,
  ⟨811, 9, 8, 6, 82⟩,
  ⟨811, 10, 8, 6, 84⟩,
  ⟨811, 32, 8, 4, 50⟩,
  ⟨811, 33, 8, 6, 84⟩,
  ⟨811, 34, 8, 6, 82⟩,
  ⟨811, 40, 8, 6, 80⟩,
  ⟨811, 41, 8, 6, 100⟩,
  ⟨811, 42, 8, 6, 100⟩,
  ⟨811, 256, 8, 8, 52⟩,
  ⟨811, 257, 6, 8, 82⟩,
  ⟨811, 258, 6, 8, 82⟩,
  ⟨811, 264, 6, 8, 82⟩,
  ⟨811, 265, 6, 8, 96⟩,
  ⟨811, 266, 6, 8, 98⟩,
  ⟨811, 288, 6, 8, 82⟩,
  ⟨811, 289, 6, 8, 98⟩,
  ⟨811, 290, 6, 8, 96⟩,
  ⟨811, 296, 6, 8, 96⟩,
  ⟨811, 297, 6, 8, 102⟩,
  ⟨811, 298, 6, 8, 102⟩,
  ⟨811, 512, 8, 8, 52⟩,
  ⟨811, 513, 6, 8, 82⟩,
  ⟨811, 514, 6, 8, 82⟩,
  ⟨811, 520, 6, 8, 82⟩,
  ⟨811, 521, 6, 8, 96⟩,
  ⟨811, 522, 6, 8, 98⟩,
  ⟨811, 544, 6, 8, 82⟩,
  ⟨811, 545, 6, 8, 98⟩,
  ⟨811, 546, 6, 8, 96⟩,
  ⟨811, 552, 6, 8, 96⟩,
  ⟨811, 553, 6, 8, 102⟩,
  ⟨811, 554, 6, 8, 102⟩,
  ⟨811, 768, 6, 10, 74⟩,
  ⟨811, 769, 4, 10, 84⟩,
  ⟨811, 770, 4, 10, 84⟩,
  ⟨811, 776, 4, 10, 90⟩,
  ⟨811, 777, 4, 10, 88⟩,
  ⟨811, 778, 4, 10, 90⟩,
  ⟨811, 800, 4, 10, 90⟩,
  ⟨811, 801, 4, 10, 90⟩,
  ⟨811, 802, 4, 10, 88⟩,
  ⟨811, 808, 4, 10, 94⟩,
  ⟨811, 809, 4, 10, 88⟩,
  ⟨811, 810, 4, 10, 88⟩,
  ⟨812, 4, 8, 8, 44⟩,
  ⟨812, 8, 8, 6, 44⟩,
  ⟨812, 32, 8, 6, 42⟩,
  ⟨812, 36, 8, 8, 68⟩,
  ⟨812, 40, 8, 8, 68⟩,
  ⟨812, 256, 8, 8, 44⟩,
  ⟨812, 260, 8, 10, 70⟩,
  ⟨812, 264, 8, 8, 70⟩,
  ⟨812, 288, 8, 8, 68⟩,
  ⟨812, 292, 8, 10, 80⟩,
  ⟨812, 296, 8, 10, 80⟩,
  ⟨812, 512, 8, 8, 44⟩,
  ⟨812, 516, 8, 10, 70⟩,
  ⟨812, 520, 8, 8, 70⟩,
  ⟨812, 544, 8, 8, 68⟩,
  ⟨812, 548, 8, 10, 80⟩,
  ⟨812, 552, 8, 10, 80⟩,
  ⟨812, 768, 6, 10, 64⟩,
  ⟨812, 772, 6, 10, 74⟩,
  ⟨812, 776, 6, 10, 74⟩,
  ⟨812, 800, 6, 10, 74⟩,
  ⟨812, 804, 6, 10, 74⟩,
  ⟨812, 808, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange811Keys : erdos1011PriceS10A6L7EdgeRange811Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange811Domain 811 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange811Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange811Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange811 {R J : Nat}
    (hR : 811 ≤ R ∧ R < 813) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange811Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange811Keys erdos1011PriceS10A6L7EdgeRange811Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange811
