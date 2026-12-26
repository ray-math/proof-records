import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange970Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange970Table : List Erdos1011PriceWitness := [
  ⟨970, 2, 8, 4, 46⟩,
  ⟨970, 8, 8, 4, 46⟩,
  ⟨970, 10, 6, 6, 76⟩,
  ⟨970, 64, 8, 8, 48⟩,
  ⟨970, 66, 6, 8, 76⟩,
  ⟨970, 72, 6, 8, 76⟩,
  ⟨970, 74, 6, 8, 90⟩,
  ⟨970, 128, 8, 8, 48⟩,
  ⟨970, 130, 6, 8, 76⟩,
  ⟨970, 136, 6, 8, 76⟩,
  ⟨970, 138, 6, 8, 90⟩,
  ⟨970, 192, 6, 8, 76⟩,
  ⟨970, 194, 6, 8, 92⟩,
  ⟨970, 200, 6, 8, 92⟩,
  ⟨970, 202, 6, 10, 96⟩,
  ⟨970, 256, 8, 8, 48⟩,
  ⟨970, 258, 6, 8, 76⟩,
  ⟨970, 264, 6, 8, 76⟩,
  ⟨970, 266, 6, 8, 90⟩,
  ⟨970, 320, 6, 8, 76⟩,
  ⟨970, 322, 6, 8, 92⟩,
  ⟨970, 328, 6, 8, 92⟩,
  ⟨970, 330, 6, 10, 96⟩,
  ⟨970, 384, 6, 8, 76⟩,
  ⟨970, 386, 6, 8, 92⟩,
  ⟨970, 392, 6, 8, 92⟩,
  ⟨970, 394, 6, 10, 96⟩,
  ⟨970, 448, 4, 10, 92⟩,
  ⟨970, 450, 4, 10, 98⟩,
  ⟨970, 456, 4, 10, 98⟩,
  ⟨970, 458, 6, 10, 94⟩,
  ⟨970, 512, 8, 8, 48⟩,
  ⟨970, 514, 6, 8, 76⟩,
  ⟨970, 520, 6, 8, 76⟩,
  ⟨970, 522, 6, 8, 90⟩,
  ⟨970, 576, 6, 8, 76⟩,
  ⟨970, 578, 6, 8, 92⟩,
  ⟨970, 584, 6, 8, 92⟩,
  ⟨970, 586, 6, 10, 96⟩,
  ⟨970, 640, 6, 8, 76⟩,
  ⟨970, 642, 6, 8, 92⟩,
  ⟨970, 648, 6, 8, 92⟩,
  ⟨970, 650, 6, 10, 96⟩,
  ⟨970, 704, 4, 10, 92⟩,
  ⟨970, 706, 4, 10, 98⟩,
  ⟨970, 712, 4, 10, 98⟩,
  ⟨970, 714, 6, 10, 94⟩,
  ⟨970, 768, 6, 8, 76⟩,
  ⟨970, 770, 6, 8, 92⟩,
  ⟨970, 776, 6, 8, 92⟩,
  ⟨970, 778, 6, 10, 96⟩,
  ⟨970, 832, 4, 10, 92⟩,
  ⟨970, 834, 4, 10, 98⟩,
  ⟨970, 840, 4, 10, 98⟩,
  ⟨970, 842, 6, 10, 94⟩,
  ⟨970, 896, 4, 10, 92⟩,
  ⟨970, 898, 4, 10, 98⟩,
  ⟨970, 904, 4, 10, 98⟩,
  ⟨970, 906, 6, 10, 94⟩,
  ⟨970, 960, 2, 12, 82⟩,
  ⟨970, 962, 0, 12, 76⟩,
  ⟨970, 968, 0, 12, 76⟩,
  ⟨970, 970, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange970Keys : erdos1011PriceS10A6L5StarRange970Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange970Domain 970 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange970Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange970Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange970 {R J : Nat}
    (hR : 970 ≤ R ∧ R < 971) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange970Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange970Keys erdos1011PriceS10A6L5StarRange970Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange970
