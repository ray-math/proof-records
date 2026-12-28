import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange726Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange726Table : List Erdos1011PriceWitness := [
  ⟨726, 2, 8, 6, 54⟩,
  ⟨726, 4, 8, 6, 54⟩,
  ⟨726, 16, 8, 4, 52⟩,
  ⟨726, 18, 8, 6, 86⟩,
  ⟨726, 20, 8, 6, 86⟩,
  ⟨726, 64, 8, 8, 54⟩,
  ⟨726, 66, 8, 8, 88⟩,
  ⟨726, 68, 8, 8, 88⟩,
  ⟨726, 80, 8, 8, 86⟩,
  ⟨726, 82, 8, 8, 106⟩,
  ⟨726, 84, 8, 8, 106⟩,
  ⟨726, 128, 8, 8, 54⟩,
  ⟨726, 130, 8, 8, 88⟩,
  ⟨726, 132, 8, 8, 88⟩,
  ⟨726, 144, 8, 8, 86⟩,
  ⟨726, 146, 8, 8, 106⟩,
  ⟨726, 148, 8, 8, 106⟩,
  ⟨726, 192, 6, 10, 86⟩,
  ⟨726, 194, 6, 10, 102⟩,
  ⟨726, 196, 6, 10, 102⟩,
  ⟨726, 208, 6, 10, 102⟩,
  ⟨726, 210, 6, 10, 108⟩,
  ⟨726, 212, 6, 10, 108⟩,
  ⟨726, 512, 8, 8, 54⟩,
  ⟨726, 514, 8, 8, 88⟩,
  ⟨726, 516, 8, 8, 88⟩,
  ⟨726, 528, 8, 8, 86⟩,
  ⟨726, 530, 8, 8, 106⟩,
  ⟨726, 532, 8, 8, 106⟩,
  ⟨726, 576, 6, 10, 86⟩,
  ⟨726, 578, 6, 10, 102⟩,
  ⟨726, 580, 6, 10, 102⟩,
  ⟨726, 592, 6, 10, 102⟩,
  ⟨726, 594, 6, 10, 108⟩,
  ⟨726, 596, 6, 10, 108⟩,
  ⟨726, 640, 6, 10, 86⟩,
  ⟨726, 642, 6, 10, 102⟩,
  ⟨726, 644, 6, 10, 102⟩,
  ⟨726, 656, 6, 10, 102⟩,
  ⟨726, 658, 6, 10, 108⟩,
  ⟨726, 660, 6, 10, 108⟩,
  ⟨726, 704, 4, 12, 94⟩,
  ⟨726, 706, 4, 12, 92⟩,
  ⟨726, 708, 4, 12, 92⟩,
  ⟨726, 720, 4, 12, 100⟩,
  ⟨726, 722, 4, 12, 90⟩,
  ⟨726, 724, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange726Keys : erdos1011PriceS10A6L5StarRange726Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange726Domain 726 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange726Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange726Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange726 {R J : Nat}
    (hR : 726 ≤ R ∧ R < 727) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange726Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange726Keys erdos1011PriceS10A6L5StarRange726Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange726
