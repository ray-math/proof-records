import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange465Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange465Table : List Erdos1011PriceWitness := [
  ⟨465, 1, 8, 8, 46⟩,
  ⟨465, 16, 8, 8, 46⟩,
  ⟨465, 64, 8, 8, 46⟩,
  ⟨465, 65, 8, 10, 72⟩,
  ⟨465, 80, 8, 10, 72⟩,
  ⟨465, 128, 8, 8, 46⟩,
  ⟨465, 129, 8, 10, 72⟩,
  ⟨465, 144, 8, 10, 72⟩,
  ⟨465, 192, 8, 10, 72⟩,
  ⟨465, 193, 8, 10, 86⟩,
  ⟨465, 208, 8, 10, 86⟩,
  ⟨465, 256, 8, 8, 46⟩,
  ⟨465, 257, 8, 10, 72⟩,
  ⟨465, 272, 8, 10, 72⟩,
  ⟨465, 320, 8, 10, 72⟩,
  ⟨465, 321, 8, 10, 86⟩,
  ⟨465, 336, 8, 10, 86⟩,
  ⟨465, 384, 8, 10, 72⟩,
  ⟨465, 385, 8, 10, 86⟩,
  ⟨465, 400, 8, 10, 86⟩,
  ⟨465, 448, 6, 12, 80⟩,
  ⟨465, 449, 6, 12, 76⟩,
  ⟨465, 464, 6, 12, 76⟩,
  ⟨466, 2, 10, 6, 48⟩,
  ⟨466, 16, 10, 6, 48⟩,
  ⟨466, 18, 8, 8, 76⟩,
  ⟨466, 64, 8, 10, 50⟩,
  ⟨466, 66, 8, 10, 76⟩,
  ⟨466, 80, 8, 10, 76⟩,
  ⟨466, 82, 8, 10, 86⟩,
  ⟨466, 128, 8, 10, 50⟩,
  ⟨466, 130, 8, 10, 76⟩,
  ⟨466, 144, 8, 10, 76⟩,
  ⟨466, 146, 8, 10, 86⟩,
  ⟨466, 192, 8, 10, 76⟩,
  ⟨466, 194, 8, 10, 88⟩,
  ⟨466, 208, 8, 10, 88⟩,
  ⟨466, 210, 8, 12, 84⟩,
  ⟨466, 256, 8, 10, 50⟩,
  ⟨466, 258, 8, 10, 76⟩,
  ⟨466, 272, 8, 10, 76⟩,
  ⟨466, 274, 8, 10, 86⟩,
  ⟨466, 320, 8, 10, 76⟩,
  ⟨466, 322, 8, 10, 88⟩,
  ⟨466, 336, 8, 10, 88⟩,
  ⟨466, 338, 8, 12, 84⟩,
  ⟨466, 384, 8, 10, 76⟩,
  ⟨466, 386, 8, 10, 88⟩,
  ⟨466, 400, 8, 10, 88⟩,
  ⟨466, 402, 8, 12, 84⟩,
  ⟨466, 448, 6, 12, 76⟩,
  ⟨466, 450, 4, 12, 74⟩,
  ⟨466, 464, 4, 12, 74⟩,
  ⟨466, 466, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange465Keys : erdos1011PriceS10A6L5StarRange465Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange465Domain 465 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange465Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange465Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange465 {R J : Nat}
    (hR : 465 ≤ R ∧ R < 467) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange465Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange465Keys erdos1011PriceS10A6L5StarRange465Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange465
