import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange984Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange984Table : List Erdos1011PriceWitness := [
  ⟨984, 8, 6, 6, 44⟩,
  ⟨984, 16, 6, 6, 44⟩,
  ⟨984, 64, 6, 6, 44⟩,
  ⟨984, 72, 6, 8, 70⟩,
  ⟨984, 80, 6, 8, 70⟩,
  ⟨984, 128, 6, 6, 44⟩,
  ⟨984, 136, 6, 8, 70⟩,
  ⟨984, 144, 6, 8, 70⟩,
  ⟨984, 192, 6, 8, 70⟩,
  ⟨984, 200, 6, 8, 88⟩,
  ⟨984, 208, 6, 8, 88⟩,
  ⟨984, 256, 6, 6, 44⟩,
  ⟨984, 264, 6, 8, 70⟩,
  ⟨984, 272, 6, 8, 70⟩,
  ⟨984, 320, 6, 8, 70⟩,
  ⟨984, 328, 6, 8, 88⟩,
  ⟨984, 336, 6, 8, 88⟩,
  ⟨984, 384, 6, 8, 70⟩,
  ⟨984, 392, 6, 8, 88⟩,
  ⟨984, 400, 6, 8, 88⟩,
  ⟨984, 448, 4, 10, 88⟩,
  ⟨984, 456, 4, 10, 94⟩,
  ⟨984, 464, 4, 10, 94⟩,
  ⟨984, 512, 6, 6, 44⟩,
  ⟨984, 520, 6, 8, 70⟩,
  ⟨984, 528, 6, 8, 70⟩,
  ⟨984, 576, 6, 8, 70⟩,
  ⟨984, 584, 6, 8, 88⟩,
  ⟨984, 592, 6, 8, 88⟩,
  ⟨984, 640, 6, 8, 70⟩,
  ⟨984, 648, 6, 8, 88⟩,
  ⟨984, 656, 6, 8, 88⟩,
  ⟨984, 704, 4, 10, 88⟩,
  ⟨984, 712, 4, 10, 94⟩,
  ⟨984, 720, 4, 10, 94⟩,
  ⟨984, 768, 6, 8, 70⟩,
  ⟨984, 776, 6, 8, 88⟩,
  ⟨984, 784, 6, 8, 88⟩,
  ⟨984, 832, 4, 10, 88⟩,
  ⟨984, 840, 4, 10, 94⟩,
  ⟨984, 848, 4, 10, 94⟩,
  ⟨984, 896, 4, 10, 88⟩,
  ⟨984, 904, 4, 10, 94⟩,
  ⟨984, 912, 4, 10, 94⟩,
  ⟨984, 960, 4, 12, 88⟩,
  ⟨984, 968, 2, 12, 84⟩,
  ⟨984, 976, 2, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange984Keys : erdos1011PriceS10A6L5StarRange984Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange984Domain 984 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange984Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange984Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange984 {R J : Nat}
    (hR : 984 ≤ R ∧ R < 985) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange984Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange984Keys erdos1011PriceS10A6L5StarRange984Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange984
