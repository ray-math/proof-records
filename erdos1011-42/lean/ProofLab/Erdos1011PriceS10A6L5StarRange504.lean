import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange504Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange504Table : List Erdos1011PriceWitness := [
  ⟨504, 8, 6, 6, 44⟩,
  ⟨504, 16, 6, 6, 44⟩,
  ⟨504, 32, 6, 6, 44⟩,
  ⟨504, 40, 6, 8, 70⟩,
  ⟨504, 48, 6, 8, 70⟩,
  ⟨504, 64, 6, 6, 44⟩,
  ⟨504, 72, 6, 8, 70⟩,
  ⟨504, 80, 6, 8, 70⟩,
  ⟨504, 96, 6, 8, 70⟩,
  ⟨504, 104, 6, 8, 88⟩,
  ⟨504, 112, 6, 8, 88⟩,
  ⟨504, 128, 6, 6, 44⟩,
  ⟨504, 136, 6, 8, 70⟩,
  ⟨504, 144, 6, 8, 70⟩,
  ⟨504, 160, 6, 8, 70⟩,
  ⟨504, 168, 6, 8, 88⟩,
  ⟨504, 176, 6, 8, 88⟩,
  ⟨504, 192, 6, 8, 70⟩,
  ⟨504, 200, 6, 8, 88⟩,
  ⟨504, 208, 6, 8, 88⟩,
  ⟨504, 224, 4, 10, 88⟩,
  ⟨504, 232, 4, 10, 94⟩,
  ⟨504, 240, 4, 10, 94⟩,
  ⟨504, 256, 6, 6, 44⟩,
  ⟨504, 264, 6, 8, 70⟩,
  ⟨504, 272, 6, 8, 70⟩,
  ⟨504, 288, 6, 8, 70⟩,
  ⟨504, 296, 6, 8, 88⟩,
  ⟨504, 304, 6, 8, 88⟩,
  ⟨504, 320, 6, 8, 70⟩,
  ⟨504, 328, 6, 8, 88⟩,
  ⟨504, 336, 6, 8, 88⟩,
  ⟨504, 352, 4, 10, 88⟩,
  ⟨504, 360, 4, 10, 94⟩,
  ⟨504, 368, 4, 10, 94⟩,
  ⟨504, 384, 6, 8, 70⟩,
  ⟨504, 392, 6, 8, 88⟩,
  ⟨504, 400, 6, 8, 88⟩,
  ⟨504, 416, 4, 10, 88⟩,
  ⟨504, 424, 4, 10, 94⟩,
  ⟨504, 432, 4, 10, 94⟩,
  ⟨504, 448, 4, 10, 88⟩,
  ⟨504, 456, 4, 10, 94⟩,
  ⟨504, 464, 4, 10, 94⟩,
  ⟨504, 480, 4, 12, 88⟩,
  ⟨504, 488, 2, 12, 84⟩,
  ⟨504, 496, 2, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange504Keys : erdos1011PriceS10A6L5StarRange504Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange504Domain 504 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange504Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange504Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange504 {R J : Nat}
    (hR : 504 ≤ R ∧ R < 505) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange504Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange504Keys erdos1011PriceS10A6L5StarRange504Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange504
