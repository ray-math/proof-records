import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange739Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange739Table : List Erdos1011PriceWitness := [
  ⟨739, 1, 6, 6, 44⟩,
  ⟨739, 2, 6, 6, 44⟩,
  ⟨739, 32, 6, 6, 44⟩,
  ⟨739, 33, 6, 8, 70⟩,
  ⟨739, 34, 6, 8, 70⟩,
  ⟨739, 64, 6, 6, 44⟩,
  ⟨739, 65, 6, 8, 70⟩,
  ⟨739, 66, 6, 8, 70⟩,
  ⟨739, 96, 6, 8, 70⟩,
  ⟨739, 97, 6, 8, 88⟩,
  ⟨739, 98, 6, 8, 88⟩,
  ⟨739, 128, 6, 6, 44⟩,
  ⟨739, 129, 6, 8, 70⟩,
  ⟨739, 130, 6, 8, 70⟩,
  ⟨739, 160, 6, 8, 70⟩,
  ⟨739, 161, 6, 8, 88⟩,
  ⟨739, 162, 6, 8, 88⟩,
  ⟨739, 192, 6, 8, 70⟩,
  ⟨739, 193, 6, 8, 88⟩,
  ⟨739, 194, 6, 8, 88⟩,
  ⟨739, 224, 4, 10, 88⟩,
  ⟨739, 225, 4, 10, 94⟩,
  ⟨739, 226, 4, 10, 94⟩,
  ⟨739, 512, 6, 6, 44⟩,
  ⟨739, 513, 6, 8, 70⟩,
  ⟨739, 514, 6, 8, 70⟩,
  ⟨739, 544, 6, 8, 70⟩,
  ⟨739, 545, 6, 8, 88⟩,
  ⟨739, 546, 6, 8, 88⟩,
  ⟨739, 576, 6, 8, 70⟩,
  ⟨739, 577, 6, 8, 88⟩,
  ⟨739, 578, 6, 8, 88⟩,
  ⟨739, 608, 4, 10, 88⟩,
  ⟨739, 609, 4, 10, 94⟩,
  ⟨739, 610, 4, 10, 94⟩,
  ⟨739, 640, 6, 8, 70⟩,
  ⟨739, 641, 6, 8, 88⟩,
  ⟨739, 642, 6, 8, 88⟩,
  ⟨739, 672, 4, 10, 88⟩,
  ⟨739, 673, 4, 10, 94⟩,
  ⟨739, 674, 4, 10, 94⟩,
  ⟨739, 704, 4, 10, 88⟩,
  ⟨739, 705, 4, 10, 94⟩,
  ⟨739, 706, 4, 10, 94⟩,
  ⟨739, 736, 4, 12, 88⟩,
  ⟨739, 737, 2, 12, 84⟩,
  ⟨739, 738, 2, 12, 84⟩,
  ⟨740, 4, 8, 6, 38⟩,
  ⟨740, 32, 8, 8, 40⟩,
  ⟨740, 36, 8, 8, 64⟩,
  ⟨740, 64, 8, 8, 40⟩,
  ⟨740, 68, 8, 8, 64⟩,
  ⟨740, 96, 6, 10, 68⟩,
  ⟨740, 100, 6, 10, 78⟩,
  ⟨740, 128, 8, 8, 40⟩,
  ⟨740, 132, 8, 8, 64⟩,
  ⟨740, 160, 6, 10, 68⟩,
  ⟨740, 164, 6, 10, 78⟩,
  ⟨740, 192, 6, 10, 68⟩,
  ⟨740, 196, 6, 10, 78⟩,
  ⟨740, 224, 6, 10, 78⟩,
  ⟨740, 228, 6, 12, 78⟩,
  ⟨740, 512, 8, 8, 40⟩,
  ⟨740, 516, 8, 8, 64⟩,
  ⟨740, 544, 6, 10, 68⟩,
  ⟨740, 548, 6, 10, 78⟩,
  ⟨740, 576, 6, 10, 68⟩,
  ⟨740, 580, 6, 10, 78⟩,
  ⟨740, 608, 6, 10, 78⟩,
  ⟨740, 612, 6, 12, 78⟩,
  ⟨740, 640, 6, 10, 68⟩,
  ⟨740, 644, 6, 10, 78⟩,
  ⟨740, 672, 6, 10, 78⟩,
  ⟨740, 676, 6, 12, 78⟩,
  ⟨740, 704, 6, 10, 78⟩,
  ⟨740, 708, 6, 12, 78⟩,
  ⟨740, 736, 4, 12, 68⟩,
  ⟨740, 740, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange739Keys : erdos1011PriceS10A6L5StarRange739Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange739Domain 739 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange739Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange739Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange739 {R J : Nat}
    (hR : 739 ≤ R ∧ R < 741) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange739Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange739Keys erdos1011PriceS10A6L5StarRange739Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange739
