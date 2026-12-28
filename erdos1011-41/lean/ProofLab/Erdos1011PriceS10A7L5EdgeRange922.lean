import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange922Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange922Table : List Erdos1011PriceWitness := [
  ⟨922, 2, 8, 4, 52⟩,
  ⟨922, 8, 8, 6, 54⟩,
  ⟨922, 10, 8, 6, 86⟩,
  ⟨922, 16, 8, 6, 54⟩,
  ⟨922, 18, 8, 6, 86⟩,
  ⟨922, 128, 8, 8, 54⟩,
  ⟨922, 130, 8, 8, 86⟩,
  ⟨922, 136, 8, 8, 88⟩,
  ⟨922, 138, 8, 8, 106⟩,
  ⟨922, 144, 8, 8, 88⟩,
  ⟨922, 146, 8, 8, 106⟩,
  ⟨922, 256, 8, 8, 54⟩,
  ⟨922, 258, 8, 8, 86⟩,
  ⟨922, 264, 8, 8, 88⟩,
  ⟨922, 266, 8, 8, 106⟩,
  ⟨922, 272, 8, 8, 88⟩,
  ⟨922, 274, 8, 8, 106⟩,
  ⟨922, 384, 6, 10, 86⟩,
  ⟨922, 386, 6, 10, 102⟩,
  ⟨922, 392, 6, 10, 102⟩,
  ⟨922, 394, 6, 10, 108⟩,
  ⟨922, 400, 6, 10, 102⟩,
  ⟨922, 402, 6, 10, 108⟩,
  ⟨922, 512, 8, 8, 54⟩,
  ⟨922, 514, 8, 8, 86⟩,
  ⟨922, 520, 8, 8, 88⟩,
  ⟨922, 522, 8, 8, 106⟩,
  ⟨922, 528, 8, 8, 88⟩,
  ⟨922, 530, 8, 8, 106⟩,
  ⟨922, 640, 6, 10, 86⟩,
  ⟨922, 642, 6, 10, 102⟩,
  ⟨922, 648, 6, 10, 102⟩,
  ⟨922, 650, 6, 10, 108⟩,
  ⟨922, 656, 6, 10, 102⟩,
  ⟨922, 658, 6, 10, 108⟩,
  ⟨922, 768, 6, 10, 86⟩,
  ⟨922, 770, 6, 10, 102⟩,
  ⟨922, 776, 6, 10, 102⟩,
  ⟨922, 778, 6, 10, 108⟩,
  ⟨922, 784, 6, 10, 102⟩,
  ⟨922, 786, 6, 10, 108⟩,
  ⟨922, 896, 4, 12, 96⟩,
  ⟨922, 898, 4, 12, 102⟩,
  ⟨922, 904, 4, 12, 96⟩,
  ⟨922, 906, 4, 12, 96⟩,
  ⟨922, 912, 4, 12, 96⟩,
  ⟨922, 914, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange922Keys : erdos1011PriceS10A7L5EdgeRange922Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange922Domain 922 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange922Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange922Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange922 {R J : Nat}
    (hR : 922 ≤ R ∧ R < 923) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange922Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange922Keys erdos1011PriceS10A7L5EdgeRange922Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange922
