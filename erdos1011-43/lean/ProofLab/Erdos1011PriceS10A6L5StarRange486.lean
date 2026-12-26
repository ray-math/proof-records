import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange486Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange486Table : List Erdos1011PriceWitness := [
  ⟨486, 2, 6, 6, 44⟩,
  ⟨486, 4, 6, 6, 44⟩,
  ⟨486, 32, 6, 6, 44⟩,
  ⟨486, 34, 6, 8, 70⟩,
  ⟨486, 36, 6, 8, 70⟩,
  ⟨486, 64, 6, 6, 44⟩,
  ⟨486, 66, 6, 8, 70⟩,
  ⟨486, 68, 6, 8, 70⟩,
  ⟨486, 96, 6, 8, 70⟩,
  ⟨486, 98, 6, 8, 88⟩,
  ⟨486, 100, 6, 8, 88⟩,
  ⟨486, 128, 6, 6, 44⟩,
  ⟨486, 130, 6, 8, 70⟩,
  ⟨486, 132, 6, 8, 70⟩,
  ⟨486, 160, 6, 8, 70⟩,
  ⟨486, 162, 6, 8, 88⟩,
  ⟨486, 164, 6, 8, 88⟩,
  ⟨486, 192, 6, 8, 70⟩,
  ⟨486, 194, 6, 8, 88⟩,
  ⟨486, 196, 6, 8, 88⟩,
  ⟨486, 224, 4, 10, 88⟩,
  ⟨486, 226, 4, 10, 94⟩,
  ⟨486, 228, 4, 10, 94⟩,
  ⟨486, 256, 6, 6, 44⟩,
  ⟨486, 258, 6, 8, 70⟩,
  ⟨486, 260, 6, 8, 70⟩,
  ⟨486, 288, 6, 8, 70⟩,
  ⟨486, 290, 6, 8, 88⟩,
  ⟨486, 292, 6, 8, 88⟩,
  ⟨486, 320, 6, 8, 70⟩,
  ⟨486, 322, 6, 8, 88⟩,
  ⟨486, 324, 6, 8, 88⟩,
  ⟨486, 352, 4, 10, 88⟩,
  ⟨486, 354, 4, 10, 94⟩,
  ⟨486, 356, 4, 10, 94⟩,
  ⟨486, 384, 6, 8, 70⟩,
  ⟨486, 386, 6, 8, 88⟩,
  ⟨486, 388, 6, 8, 88⟩,
  ⟨486, 416, 4, 10, 88⟩,
  ⟨486, 418, 4, 10, 94⟩,
  ⟨486, 420, 4, 10, 94⟩,
  ⟨486, 448, 4, 10, 88⟩,
  ⟨486, 450, 4, 10, 94⟩,
  ⟨486, 452, 4, 10, 94⟩,
  ⟨486, 480, 4, 12, 88⟩,
  ⟨486, 482, 2, 12, 84⟩,
  ⟨486, 484, 2, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange486Keys : erdos1011PriceS10A6L5StarRange486Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange486Domain 486 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange486Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange486Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange486 {R J : Nat}
    (hR : 486 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange486Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange486Keys erdos1011PriceS10A6L5StarRange486Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange486
