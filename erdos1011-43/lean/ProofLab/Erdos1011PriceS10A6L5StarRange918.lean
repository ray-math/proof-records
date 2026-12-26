import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange918Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange918Table : List Erdos1011PriceWitness := [
  ⟨918, 2, 8, 6, 54⟩,
  ⟨918, 4, 8, 6, 54⟩,
  ⟨918, 16, 8, 4, 52⟩,
  ⟨918, 18, 8, 6, 86⟩,
  ⟨918, 20, 8, 6, 86⟩,
  ⟨918, 128, 8, 8, 54⟩,
  ⟨918, 130, 8, 8, 88⟩,
  ⟨918, 132, 8, 8, 88⟩,
  ⟨918, 144, 8, 8, 86⟩,
  ⟨918, 146, 8, 8, 106⟩,
  ⟨918, 148, 8, 8, 106⟩,
  ⟨918, 256, 8, 8, 54⟩,
  ⟨918, 258, 8, 8, 88⟩,
  ⟨918, 260, 8, 8, 88⟩,
  ⟨918, 272, 8, 8, 86⟩,
  ⟨918, 274, 8, 8, 106⟩,
  ⟨918, 276, 8, 8, 106⟩,
  ⟨918, 384, 6, 10, 86⟩,
  ⟨918, 386, 6, 10, 102⟩,
  ⟨918, 388, 6, 10, 102⟩,
  ⟨918, 400, 6, 10, 102⟩,
  ⟨918, 402, 6, 10, 108⟩,
  ⟨918, 404, 6, 10, 108⟩,
  ⟨918, 512, 8, 8, 54⟩,
  ⟨918, 514, 8, 8, 88⟩,
  ⟨918, 516, 8, 8, 88⟩,
  ⟨918, 528, 8, 8, 86⟩,
  ⟨918, 530, 8, 8, 106⟩,
  ⟨918, 532, 8, 8, 106⟩,
  ⟨918, 640, 6, 10, 86⟩,
  ⟨918, 642, 6, 10, 102⟩,
  ⟨918, 644, 6, 10, 102⟩,
  ⟨918, 656, 6, 10, 102⟩,
  ⟨918, 658, 6, 10, 108⟩,
  ⟨918, 660, 6, 10, 108⟩,
  ⟨918, 768, 6, 10, 86⟩,
  ⟨918, 770, 6, 10, 102⟩,
  ⟨918, 772, 6, 10, 102⟩,
  ⟨918, 784, 6, 10, 102⟩,
  ⟨918, 786, 6, 10, 108⟩,
  ⟨918, 788, 6, 10, 108⟩,
  ⟨918, 896, 4, 12, 94⟩,
  ⟨918, 898, 4, 12, 92⟩,
  ⟨918, 900, 4, 12, 92⟩,
  ⟨918, 912, 4, 12, 100⟩,
  ⟨918, 914, 4, 12, 90⟩,
  ⟨918, 916, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange918Keys : erdos1011PriceS10A6L5StarRange918Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange918Domain 918 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange918Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange918Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange918 {R J : Nat}
    (hR : 918 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange918Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange918Keys erdos1011PriceS10A6L5StarRange918Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange918
