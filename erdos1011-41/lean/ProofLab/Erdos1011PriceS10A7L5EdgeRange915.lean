import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange915Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange915Table : List Erdos1011PriceWitness := [
  ⟨915, 1, 8, 8, 48⟩,
  ⟨915, 2, 8, 6, 48⟩,
  ⟨915, 16, 8, 6, 48⟩,
  ⟨915, 18, 6, 8, 80⟩,
  ⟨915, 128, 8, 8, 48⟩,
  ⟨915, 129, 6, 8, 80⟩,
  ⟨915, 130, 6, 8, 80⟩,
  ⟨915, 144, 6, 8, 80⟩,
  ⟨915, 146, 6, 8, 96⟩,
  ⟨915, 256, 8, 8, 48⟩,
  ⟨915, 257, 6, 8, 80⟩,
  ⟨915, 258, 6, 8, 80⟩,
  ⟨915, 272, 6, 8, 80⟩,
  ⟨915, 274, 6, 8, 96⟩,
  ⟨915, 384, 6, 8, 80⟩,
  ⟨915, 385, 6, 10, 96⟩,
  ⟨915, 386, 6, 10, 96⟩,
  ⟨915, 400, 6, 10, 96⟩,
  ⟨915, 402, 6, 10, 102⟩,
  ⟨915, 512, 8, 8, 48⟩,
  ⟨915, 513, 6, 8, 80⟩,
  ⟨915, 514, 6, 8, 80⟩,
  ⟨915, 528, 6, 8, 80⟩,
  ⟨915, 530, 6, 8, 96⟩,
  ⟨915, 640, 6, 8, 80⟩,
  ⟨915, 641, 6, 10, 96⟩,
  ⟨915, 642, 6, 10, 96⟩,
  ⟨915, 656, 6, 10, 96⟩,
  ⟨915, 658, 6, 10, 102⟩,
  ⟨915, 768, 6, 8, 80⟩,
  ⟨915, 769, 6, 10, 96⟩,
  ⟨915, 770, 6, 10, 96⟩,
  ⟨915, 784, 6, 10, 96⟩,
  ⟨915, 786, 6, 10, 102⟩,
  ⟨915, 896, 6, 10, 96⟩,
  ⟨915, 897, 4, 12, 104⟩,
  ⟨915, 898, 6, 12, 104⟩,
  ⟨915, 912, 6, 12, 104⟩,
  ⟨915, 914, 6, 12, 100⟩,
  ⟨916, 4, 10, 6, 48⟩,
  ⟨916, 16, 10, 6, 48⟩,
  ⟨916, 20, 8, 8, 76⟩,
  ⟨916, 128, 8, 10, 50⟩,
  ⟨916, 132, 8, 10, 76⟩,
  ⟨916, 144, 8, 10, 76⟩,
  ⟨916, 148, 8, 10, 86⟩,
  ⟨916, 256, 8, 10, 50⟩,
  ⟨916, 260, 8, 10, 76⟩,
  ⟨916, 272, 8, 10, 76⟩,
  ⟨916, 276, 8, 10, 86⟩,
  ⟨916, 384, 8, 10, 76⟩,
  ⟨916, 388, 8, 10, 88⟩,
  ⟨916, 400, 8, 10, 88⟩,
  ⟨916, 404, 8, 12, 84⟩,
  ⟨916, 512, 8, 10, 50⟩,
  ⟨916, 516, 8, 10, 76⟩,
  ⟨916, 528, 8, 10, 76⟩,
  ⟨916, 532, 8, 10, 86⟩,
  ⟨916, 640, 8, 10, 76⟩,
  ⟨916, 644, 8, 10, 88⟩,
  ⟨916, 656, 8, 10, 88⟩,
  ⟨916, 660, 8, 12, 84⟩,
  ⟨916, 768, 8, 10, 76⟩,
  ⟨916, 772, 8, 10, 88⟩,
  ⟨916, 784, 8, 10, 88⟩,
  ⟨916, 788, 8, 12, 84⟩,
  ⟨916, 896, 6, 12, 80⟩,
  ⟨916, 900, 4, 12, 80⟩,
  ⟨916, 912, 4, 12, 80⟩,
  ⟨916, 916, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange915Keys : erdos1011PriceS10A7L5EdgeRange915Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange915Domain 915 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange915Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange915Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange915 {R J : Nat}
    (hR : 915 ≤ R ∧ R < 917) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange915Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange915Keys erdos1011PriceS10A7L5EdgeRange915Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange915
