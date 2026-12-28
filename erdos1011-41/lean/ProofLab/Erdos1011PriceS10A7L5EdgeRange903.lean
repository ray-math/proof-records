import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange903Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange903Table : List Erdos1011PriceWitness := [
  ⟨903, 1, 8, 6, 48⟩,
  ⟨903, 2, 8, 8, 48⟩,
  ⟨903, 4, 8, 6, 48⟩,
  ⟨903, 5, 6, 8, 80⟩,
  ⟨903, 128, 8, 8, 48⟩,
  ⟨903, 129, 6, 8, 80⟩,
  ⟨903, 130, 6, 8, 80⟩,
  ⟨903, 132, 6, 8, 80⟩,
  ⟨903, 133, 6, 8, 96⟩,
  ⟨903, 256, 8, 8, 48⟩,
  ⟨903, 257, 6, 8, 80⟩,
  ⟨903, 258, 6, 8, 80⟩,
  ⟨903, 260, 6, 8, 80⟩,
  ⟨903, 261, 6, 8, 96⟩,
  ⟨903, 384, 6, 8, 80⟩,
  ⟨903, 385, 6, 10, 96⟩,
  ⟨903, 386, 6, 10, 96⟩,
  ⟨903, 388, 6, 10, 96⟩,
  ⟨903, 389, 6, 10, 102⟩,
  ⟨903, 512, 8, 8, 48⟩,
  ⟨903, 513, 6, 8, 80⟩,
  ⟨903, 514, 6, 8, 80⟩,
  ⟨903, 516, 6, 8, 80⟩,
  ⟨903, 517, 6, 8, 96⟩,
  ⟨903, 640, 6, 8, 80⟩,
  ⟨903, 641, 6, 10, 96⟩,
  ⟨903, 642, 6, 10, 96⟩,
  ⟨903, 644, 6, 10, 96⟩,
  ⟨903, 645, 6, 10, 102⟩,
  ⟨903, 768, 6, 8, 80⟩,
  ⟨903, 769, 6, 10, 96⟩,
  ⟨903, 770, 6, 10, 96⟩,
  ⟨903, 772, 6, 10, 96⟩,
  ⟨903, 773, 6, 10, 102⟩,
  ⟨903, 896, 6, 10, 96⟩,
  ⟨903, 897, 6, 12, 104⟩,
  ⟨903, 898, 4, 12, 104⟩,
  ⟨903, 900, 6, 12, 104⟩,
  ⟨903, 901, 6, 12, 100⟩,
  ⟨904, 8, 10, 8, 38⟩,
  ⟨904, 128, 10, 10, 40⟩,
  ⟨904, 136, 10, 10, 60⟩,
  ⟨904, 256, 10, 10, 40⟩,
  ⟨904, 264, 10, 10, 60⟩,
  ⟨904, 384, 8, 12, 62⟩,
  ⟨904, 392, 8, 12, 66⟩,
  ⟨904, 512, 10, 10, 40⟩,
  ⟨904, 520, 10, 10, 60⟩,
  ⟨904, 640, 8, 12, 62⟩,
  ⟨904, 648, 8, 12, 66⟩,
  ⟨904, 768, 8, 12, 62⟩,
  ⟨904, 776, 8, 12, 66⟩,
  ⟨904, 896, 6, 12, 64⟩,
  ⟨904, 904, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange903Keys : erdos1011PriceS10A7L5EdgeRange903Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange903Domain 903 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange903Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange903Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange903 {R J : Nat}
    (hR : 903 ≤ R ∧ R < 905) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange903Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange903Keys erdos1011PriceS10A7L5EdgeRange903Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange903
