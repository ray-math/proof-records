import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange744Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange744Table : List Erdos1011PriceWitness := [
  ⟨744, 8, 8, 6, 38⟩,
  ⟨744, 32, 8, 8, 40⟩,
  ⟨744, 40, 8, 8, 64⟩,
  ⟨744, 64, 8, 8, 40⟩,
  ⟨744, 72, 8, 8, 64⟩,
  ⟨744, 96, 6, 10, 68⟩,
  ⟨744, 104, 6, 10, 78⟩,
  ⟨744, 128, 8, 8, 40⟩,
  ⟨744, 136, 8, 8, 64⟩,
  ⟨744, 160, 6, 10, 68⟩,
  ⟨744, 168, 6, 10, 78⟩,
  ⟨744, 192, 6, 10, 68⟩,
  ⟨744, 200, 6, 10, 78⟩,
  ⟨744, 224, 6, 10, 78⟩,
  ⟨744, 232, 6, 12, 78⟩,
  ⟨744, 512, 8, 8, 40⟩,
  ⟨744, 520, 8, 8, 64⟩,
  ⟨744, 544, 6, 10, 68⟩,
  ⟨744, 552, 6, 10, 78⟩,
  ⟨744, 576, 6, 10, 68⟩,
  ⟨744, 584, 6, 10, 78⟩,
  ⟨744, 608, 6, 10, 78⟩,
  ⟨744, 616, 6, 12, 78⟩,
  ⟨744, 640, 6, 10, 68⟩,
  ⟨744, 648, 6, 10, 78⟩,
  ⟨744, 672, 6, 10, 78⟩,
  ⟨744, 680, 6, 12, 78⟩,
  ⟨744, 704, 6, 10, 78⟩,
  ⟨744, 712, 6, 12, 78⟩,
  ⟨744, 736, 4, 12, 68⟩,
  ⟨744, 744, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange744Keys : erdos1011PriceS10A6L5StarRange744Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange744Domain 744 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange744Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange744Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange744 {R J : Nat}
    (hR : 744 ≤ R ∧ R < 745) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange744Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange744Keys erdos1011PriceS10A6L5StarRange744Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange744
