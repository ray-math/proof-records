import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange978Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange978Table : List Erdos1011PriceWitness := [
  ⟨978, 2, 8, 4, 46⟩,
  ⟨978, 16, 8, 4, 46⟩,
  ⟨978, 18, 6, 6, 76⟩,
  ⟨978, 64, 8, 8, 48⟩,
  ⟨978, 66, 6, 8, 76⟩,
  ⟨978, 80, 6, 8, 76⟩,
  ⟨978, 82, 6, 8, 90⟩,
  ⟨978, 128, 8, 8, 48⟩,
  ⟨978, 130, 6, 8, 76⟩,
  ⟨978, 144, 6, 8, 76⟩,
  ⟨978, 146, 6, 8, 90⟩,
  ⟨978, 192, 6, 8, 76⟩,
  ⟨978, 194, 6, 8, 92⟩,
  ⟨978, 208, 6, 8, 92⟩,
  ⟨978, 210, 6, 10, 96⟩,
  ⟨978, 256, 8, 8, 48⟩,
  ⟨978, 258, 6, 8, 76⟩,
  ⟨978, 272, 6, 8, 76⟩,
  ⟨978, 274, 6, 8, 90⟩,
  ⟨978, 320, 6, 8, 76⟩,
  ⟨978, 322, 6, 8, 92⟩,
  ⟨978, 336, 6, 8, 92⟩,
  ⟨978, 338, 6, 10, 96⟩,
  ⟨978, 384, 6, 8, 76⟩,
  ⟨978, 386, 6, 8, 92⟩,
  ⟨978, 400, 6, 8, 92⟩,
  ⟨978, 402, 6, 10, 96⟩,
  ⟨978, 448, 4, 10, 92⟩,
  ⟨978, 450, 4, 10, 98⟩,
  ⟨978, 464, 4, 10, 98⟩,
  ⟨978, 466, 6, 10, 94⟩,
  ⟨978, 512, 8, 8, 48⟩,
  ⟨978, 514, 6, 8, 76⟩,
  ⟨978, 528, 6, 8, 76⟩,
  ⟨978, 530, 6, 8, 90⟩,
  ⟨978, 576, 6, 8, 76⟩,
  ⟨978, 578, 6, 8, 92⟩,
  ⟨978, 592, 6, 8, 92⟩,
  ⟨978, 594, 6, 10, 96⟩,
  ⟨978, 640, 6, 8, 76⟩,
  ⟨978, 642, 6, 8, 92⟩,
  ⟨978, 656, 6, 8, 92⟩,
  ⟨978, 658, 6, 10, 96⟩,
  ⟨978, 704, 4, 10, 92⟩,
  ⟨978, 706, 4, 10, 98⟩,
  ⟨978, 720, 4, 10, 98⟩,
  ⟨978, 722, 6, 10, 94⟩,
  ⟨978, 768, 6, 8, 76⟩,
  ⟨978, 770, 6, 8, 92⟩,
  ⟨978, 784, 6, 8, 92⟩,
  ⟨978, 786, 6, 10, 96⟩,
  ⟨978, 832, 4, 10, 92⟩,
  ⟨978, 834, 4, 10, 98⟩,
  ⟨978, 848, 4, 10, 98⟩,
  ⟨978, 850, 6, 10, 94⟩,
  ⟨978, 896, 4, 10, 92⟩,
  ⟨978, 898, 4, 10, 98⟩,
  ⟨978, 912, 4, 10, 98⟩,
  ⟨978, 914, 6, 10, 94⟩,
  ⟨978, 960, 2, 12, 82⟩,
  ⟨978, 962, 0, 12, 76⟩,
  ⟨978, 976, 0, 12, 76⟩,
  ⟨978, 978, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange978Keys : erdos1011PriceS10A6L5StarRange978Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange978Domain 978 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange978Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange978Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange978 {R J : Nat}
    (hR : 978 ≤ R ∧ R < 979) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange978Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange978Keys erdos1011PriceS10A6L5StarRange978Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange978
