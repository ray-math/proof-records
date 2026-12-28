import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange756Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange756Table : List Erdos1011PriceWitness := [
  ⟨756, 4, 8, 4, 46⟩,
  ⟨756, 16, 8, 4, 46⟩,
  ⟨756, 20, 6, 6, 76⟩,
  ⟨756, 32, 8, 8, 48⟩,
  ⟨756, 36, 6, 8, 76⟩,
  ⟨756, 48, 6, 8, 76⟩,
  ⟨756, 52, 6, 8, 90⟩,
  ⟨756, 64, 8, 8, 48⟩,
  ⟨756, 68, 6, 8, 76⟩,
  ⟨756, 80, 6, 8, 76⟩,
  ⟨756, 84, 6, 8, 90⟩,
  ⟨756, 96, 6, 8, 76⟩,
  ⟨756, 100, 6, 8, 92⟩,
  ⟨756, 112, 6, 8, 92⟩,
  ⟨756, 116, 6, 10, 96⟩,
  ⟨756, 128, 8, 8, 48⟩,
  ⟨756, 132, 6, 8, 76⟩,
  ⟨756, 144, 6, 8, 76⟩,
  ⟨756, 148, 6, 8, 90⟩,
  ⟨756, 160, 6, 8, 76⟩,
  ⟨756, 164, 6, 8, 92⟩,
  ⟨756, 176, 6, 8, 92⟩,
  ⟨756, 180, 6, 10, 96⟩,
  ⟨756, 192, 6, 8, 76⟩,
  ⟨756, 196, 6, 8, 92⟩,
  ⟨756, 208, 6, 8, 92⟩,
  ⟨756, 212, 6, 10, 96⟩,
  ⟨756, 224, 4, 10, 92⟩,
  ⟨756, 228, 4, 10, 98⟩,
  ⟨756, 240, 4, 10, 98⟩,
  ⟨756, 244, 6, 10, 94⟩,
  ⟨756, 512, 8, 8, 48⟩,
  ⟨756, 516, 6, 8, 76⟩,
  ⟨756, 528, 6, 8, 76⟩,
  ⟨756, 532, 6, 8, 90⟩,
  ⟨756, 544, 6, 8, 76⟩,
  ⟨756, 548, 6, 8, 92⟩,
  ⟨756, 560, 6, 8, 92⟩,
  ⟨756, 564, 6, 10, 96⟩,
  ⟨756, 576, 6, 8, 76⟩,
  ⟨756, 580, 6, 8, 92⟩,
  ⟨756, 592, 6, 8, 92⟩,
  ⟨756, 596, 6, 10, 96⟩,
  ⟨756, 608, 4, 10, 92⟩,
  ⟨756, 612, 4, 10, 98⟩,
  ⟨756, 624, 4, 10, 98⟩,
  ⟨756, 628, 6, 10, 94⟩,
  ⟨756, 640, 6, 8, 76⟩,
  ⟨756, 644, 6, 8, 92⟩,
  ⟨756, 656, 6, 8, 92⟩,
  ⟨756, 660, 6, 10, 96⟩,
  ⟨756, 672, 4, 10, 92⟩,
  ⟨756, 676, 4, 10, 98⟩,
  ⟨756, 688, 4, 10, 98⟩,
  ⟨756, 692, 6, 10, 94⟩,
  ⟨756, 704, 4, 10, 92⟩,
  ⟨756, 708, 4, 10, 98⟩,
  ⟨756, 720, 4, 10, 98⟩,
  ⟨756, 724, 6, 10, 94⟩,
  ⟨756, 736, 2, 12, 82⟩,
  ⟨756, 740, 0, 12, 76⟩,
  ⟨756, 752, 0, 12, 76⟩,
  ⟨756, 756, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange756Keys : erdos1011PriceS10A6L5StarRange756Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange756Domain 756 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange756Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange756Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange756 {R J : Nat}
    (hR : 756 ≤ R ∧ R < 757) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange756Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange756Keys erdos1011PriceS10A6L5StarRange756Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange756
