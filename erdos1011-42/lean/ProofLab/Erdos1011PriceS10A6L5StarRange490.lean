import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange490Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange490Table : List Erdos1011PriceWitness := [
  ⟨490, 2, 8, 4, 46⟩,
  ⟨490, 8, 8, 4, 46⟩,
  ⟨490, 10, 6, 6, 76⟩,
  ⟨490, 32, 8, 8, 48⟩,
  ⟨490, 34, 6, 8, 76⟩,
  ⟨490, 40, 6, 8, 76⟩,
  ⟨490, 42, 6, 8, 90⟩,
  ⟨490, 64, 8, 8, 48⟩,
  ⟨490, 66, 6, 8, 76⟩,
  ⟨490, 72, 6, 8, 76⟩,
  ⟨490, 74, 6, 8, 90⟩,
  ⟨490, 96, 6, 8, 76⟩,
  ⟨490, 98, 6, 8, 92⟩,
  ⟨490, 104, 6, 8, 92⟩,
  ⟨490, 106, 6, 10, 96⟩,
  ⟨490, 128, 8, 8, 48⟩,
  ⟨490, 130, 6, 8, 76⟩,
  ⟨490, 136, 6, 8, 76⟩,
  ⟨490, 138, 6, 8, 90⟩,
  ⟨490, 160, 6, 8, 76⟩,
  ⟨490, 162, 6, 8, 92⟩,
  ⟨490, 168, 6, 8, 92⟩,
  ⟨490, 170, 6, 10, 96⟩,
  ⟨490, 192, 6, 8, 76⟩,
  ⟨490, 194, 6, 8, 92⟩,
  ⟨490, 200, 6, 8, 92⟩,
  ⟨490, 202, 6, 10, 96⟩,
  ⟨490, 224, 4, 10, 92⟩,
  ⟨490, 226, 4, 10, 98⟩,
  ⟨490, 232, 4, 10, 98⟩,
  ⟨490, 234, 6, 10, 94⟩,
  ⟨490, 256, 8, 8, 48⟩,
  ⟨490, 258, 6, 8, 76⟩,
  ⟨490, 264, 6, 8, 76⟩,
  ⟨490, 266, 6, 8, 90⟩,
  ⟨490, 288, 6, 8, 76⟩,
  ⟨490, 290, 6, 8, 92⟩,
  ⟨490, 296, 6, 8, 92⟩,
  ⟨490, 298, 6, 10, 96⟩,
  ⟨490, 320, 6, 8, 76⟩,
  ⟨490, 322, 6, 8, 92⟩,
  ⟨490, 328, 6, 8, 92⟩,
  ⟨490, 330, 6, 10, 96⟩,
  ⟨490, 352, 4, 10, 92⟩,
  ⟨490, 354, 4, 10, 98⟩,
  ⟨490, 360, 4, 10, 98⟩,
  ⟨490, 362, 6, 10, 94⟩,
  ⟨490, 384, 6, 8, 76⟩,
  ⟨490, 386, 6, 8, 92⟩,
  ⟨490, 392, 6, 8, 92⟩,
  ⟨490, 394, 6, 10, 96⟩,
  ⟨490, 416, 4, 10, 92⟩,
  ⟨490, 418, 4, 10, 98⟩,
  ⟨490, 424, 4, 10, 98⟩,
  ⟨490, 426, 6, 10, 94⟩,
  ⟨490, 448, 4, 10, 92⟩,
  ⟨490, 450, 4, 10, 98⟩,
  ⟨490, 456, 4, 10, 98⟩,
  ⟨490, 458, 6, 10, 94⟩,
  ⟨490, 480, 2, 12, 82⟩,
  ⟨490, 482, 0, 12, 76⟩,
  ⟨490, 488, 0, 12, 76⟩,
  ⟨490, 490, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange490Keys : erdos1011PriceS10A6L5StarRange490Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange490Domain 490 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange490Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange490Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange490 {R J : Nat}
    (hR : 490 ≤ R ∧ R < 491) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange490Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange490Keys erdos1011PriceS10A6L5StarRange490Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange490
