import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange742Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange742Table : List Erdos1011PriceWitness := [
  ⟨742, 2, 6, 6, 44⟩,
  ⟨742, 4, 6, 6, 44⟩,
  ⟨742, 32, 6, 6, 44⟩,
  ⟨742, 34, 6, 8, 70⟩,
  ⟨742, 36, 6, 8, 70⟩,
  ⟨742, 64, 6, 6, 44⟩,
  ⟨742, 66, 6, 8, 70⟩,
  ⟨742, 68, 6, 8, 70⟩,
  ⟨742, 96, 6, 8, 70⟩,
  ⟨742, 98, 6, 8, 88⟩,
  ⟨742, 100, 6, 8, 88⟩,
  ⟨742, 128, 6, 6, 44⟩,
  ⟨742, 130, 6, 8, 70⟩,
  ⟨742, 132, 6, 8, 70⟩,
  ⟨742, 160, 6, 8, 70⟩,
  ⟨742, 162, 6, 8, 88⟩,
  ⟨742, 164, 6, 8, 88⟩,
  ⟨742, 192, 6, 8, 70⟩,
  ⟨742, 194, 6, 8, 88⟩,
  ⟨742, 196, 6, 8, 88⟩,
  ⟨742, 224, 4, 10, 88⟩,
  ⟨742, 226, 4, 10, 94⟩,
  ⟨742, 228, 4, 10, 94⟩,
  ⟨742, 512, 6, 6, 44⟩,
  ⟨742, 514, 6, 8, 70⟩,
  ⟨742, 516, 6, 8, 70⟩,
  ⟨742, 544, 6, 8, 70⟩,
  ⟨742, 546, 6, 8, 88⟩,
  ⟨742, 548, 6, 8, 88⟩,
  ⟨742, 576, 6, 8, 70⟩,
  ⟨742, 578, 6, 8, 88⟩,
  ⟨742, 580, 6, 8, 88⟩,
  ⟨742, 608, 4, 10, 88⟩,
  ⟨742, 610, 4, 10, 94⟩,
  ⟨742, 612, 4, 10, 94⟩,
  ⟨742, 640, 6, 8, 70⟩,
  ⟨742, 642, 6, 8, 88⟩,
  ⟨742, 644, 6, 8, 88⟩,
  ⟨742, 672, 4, 10, 88⟩,
  ⟨742, 674, 4, 10, 94⟩,
  ⟨742, 676, 4, 10, 94⟩,
  ⟨742, 704, 4, 10, 88⟩,
  ⟨742, 706, 4, 10, 94⟩,
  ⟨742, 708, 4, 10, 94⟩,
  ⟨742, 736, 4, 12, 88⟩,
  ⟨742, 738, 2, 12, 84⟩,
  ⟨742, 740, 2, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange742Keys : erdos1011PriceS10A6L5StarRange742Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange742Domain 742 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange742Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange742Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange742 {R J : Nat}
    (hR : 742 ≤ R ∧ R < 743) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange742Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange742Keys erdos1011PriceS10A6L5StarRange742Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange742
