import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange488Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange488Table : List Erdos1011PriceWitness := [
  ⟨488, 8, 8, 6, 38⟩,
  ⟨488, 32, 8, 8, 40⟩,
  ⟨488, 40, 8, 8, 64⟩,
  ⟨488, 64, 8, 8, 40⟩,
  ⟨488, 72, 8, 8, 64⟩,
  ⟨488, 96, 6, 10, 68⟩,
  ⟨488, 104, 6, 10, 78⟩,
  ⟨488, 128, 8, 8, 40⟩,
  ⟨488, 136, 8, 8, 64⟩,
  ⟨488, 160, 6, 10, 68⟩,
  ⟨488, 168, 6, 10, 78⟩,
  ⟨488, 192, 6, 10, 68⟩,
  ⟨488, 200, 6, 10, 78⟩,
  ⟨488, 224, 6, 10, 78⟩,
  ⟨488, 232, 6, 12, 78⟩,
  ⟨488, 256, 8, 8, 40⟩,
  ⟨488, 264, 8, 8, 64⟩,
  ⟨488, 288, 6, 10, 68⟩,
  ⟨488, 296, 6, 10, 78⟩,
  ⟨488, 320, 6, 10, 68⟩,
  ⟨488, 328, 6, 10, 78⟩,
  ⟨488, 352, 6, 10, 78⟩,
  ⟨488, 360, 6, 12, 78⟩,
  ⟨488, 384, 6, 10, 68⟩,
  ⟨488, 392, 6, 10, 78⟩,
  ⟨488, 416, 6, 10, 78⟩,
  ⟨488, 424, 6, 12, 78⟩,
  ⟨488, 448, 6, 10, 78⟩,
  ⟨488, 456, 6, 12, 78⟩,
  ⟨488, 480, 4, 12, 68⟩,
  ⟨488, 488, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange488Keys : erdos1011PriceS10A6L5StarRange488Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange488Domain 488 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange488Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange488Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange488 {R J : Nat}
    (hR : 488 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange488Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange488Keys erdos1011PriceS10A6L5StarRange488Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange488
