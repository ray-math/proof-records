import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange869Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange869Table : List Erdos1011PriceWitness := [
  ⟨869, 1, 8, 4, 46⟩,
  ⟨869, 4, 8, 4, 46⟩,
  ⟨869, 5, 6, 6, 76⟩,
  ⟨869, 32, 8, 8, 48⟩,
  ⟨869, 33, 6, 8, 76⟩,
  ⟨869, 36, 6, 8, 76⟩,
  ⟨869, 37, 6, 8, 90⟩,
  ⟨869, 64, 8, 8, 48⟩,
  ⟨869, 65, 6, 8, 76⟩,
  ⟨869, 68, 6, 8, 76⟩,
  ⟨869, 69, 6, 8, 90⟩,
  ⟨869, 96, 6, 8, 76⟩,
  ⟨869, 97, 6, 8, 92⟩,
  ⟨869, 100, 6, 8, 92⟩,
  ⟨869, 101, 6, 10, 96⟩,
  ⟨869, 256, 8, 8, 48⟩,
  ⟨869, 257, 6, 8, 76⟩,
  ⟨869, 260, 6, 8, 76⟩,
  ⟨869, 261, 6, 8, 90⟩,
  ⟨869, 288, 6, 8, 76⟩,
  ⟨869, 289, 6, 8, 92⟩,
  ⟨869, 292, 6, 8, 92⟩,
  ⟨869, 293, 6, 10, 96⟩,
  ⟨869, 320, 6, 8, 76⟩,
  ⟨869, 321, 6, 8, 92⟩,
  ⟨869, 324, 6, 8, 92⟩,
  ⟨869, 325, 6, 10, 96⟩,
  ⟨869, 352, 4, 10, 92⟩,
  ⟨869, 353, 4, 10, 98⟩,
  ⟨869, 356, 4, 10, 98⟩,
  ⟨869, 357, 6, 10, 94⟩,
  ⟨869, 512, 8, 8, 48⟩,
  ⟨869, 513, 6, 8, 76⟩,
  ⟨869, 516, 6, 8, 76⟩,
  ⟨869, 517, 6, 8, 90⟩,
  ⟨869, 544, 6, 8, 76⟩,
  ⟨869, 545, 6, 8, 92⟩,
  ⟨869, 548, 6, 8, 92⟩,
  ⟨869, 549, 6, 10, 96⟩,
  ⟨869, 576, 6, 8, 76⟩,
  ⟨869, 577, 6, 8, 92⟩,
  ⟨869, 580, 6, 8, 92⟩,
  ⟨869, 581, 6, 10, 96⟩,
  ⟨869, 608, 4, 10, 92⟩,
  ⟨869, 609, 4, 10, 98⟩,
  ⟨869, 612, 4, 10, 98⟩,
  ⟨869, 613, 6, 10, 94⟩,
  ⟨869, 768, 6, 8, 76⟩,
  ⟨869, 769, 6, 8, 92⟩,
  ⟨869, 772, 6, 8, 92⟩,
  ⟨869, 773, 6, 10, 96⟩,
  ⟨869, 800, 4, 10, 92⟩,
  ⟨869, 801, 4, 10, 98⟩,
  ⟨869, 804, 4, 10, 98⟩,
  ⟨869, 805, 6, 10, 94⟩,
  ⟨869, 832, 4, 10, 92⟩,
  ⟨869, 833, 4, 10, 98⟩,
  ⟨869, 836, 4, 10, 98⟩,
  ⟨869, 837, 6, 10, 94⟩,
  ⟨869, 864, 2, 12, 82⟩,
  ⟨869, 865, 0, 12, 76⟩,
  ⟨869, 868, 0, 12, 76⟩,
  ⟨869, 869, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange869Keys : erdos1011PriceS10A6L5StarRange869Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange869Domain 869 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange869Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange869Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange869 {R J : Nat}
    (hR : 869 ≤ R ∧ R < 870) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange869Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange869Keys erdos1011PriceS10A6L5StarRange869Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange869
