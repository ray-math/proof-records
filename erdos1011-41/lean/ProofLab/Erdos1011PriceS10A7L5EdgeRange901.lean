import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange901Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange901Table : List Erdos1011PriceWitness := [
  ⟨901, 1, 10, 6, 48⟩,
  ⟨901, 4, 10, 6, 48⟩,
  ⟨901, 5, 8, 8, 76⟩,
  ⟨901, 128, 8, 10, 50⟩,
  ⟨901, 129, 8, 10, 76⟩,
  ⟨901, 132, 8, 10, 76⟩,
  ⟨901, 133, 8, 10, 86⟩,
  ⟨901, 256, 8, 10, 50⟩,
  ⟨901, 257, 8, 10, 76⟩,
  ⟨901, 260, 8, 10, 76⟩,
  ⟨901, 261, 8, 10, 86⟩,
  ⟨901, 384, 8, 10, 76⟩,
  ⟨901, 385, 8, 10, 88⟩,
  ⟨901, 388, 8, 10, 88⟩,
  ⟨901, 389, 8, 12, 84⟩,
  ⟨901, 512, 8, 10, 50⟩,
  ⟨901, 513, 8, 10, 76⟩,
  ⟨901, 516, 8, 10, 76⟩,
  ⟨901, 517, 8, 10, 86⟩,
  ⟨901, 640, 8, 10, 76⟩,
  ⟨901, 641, 8, 10, 88⟩,
  ⟨901, 644, 8, 10, 88⟩,
  ⟨901, 645, 8, 12, 84⟩,
  ⟨901, 768, 8, 10, 76⟩,
  ⟨901, 769, 8, 10, 88⟩,
  ⟨901, 772, 8, 10, 88⟩,
  ⟨901, 773, 8, 12, 84⟩,
  ⟨901, 896, 6, 12, 80⟩,
  ⟨901, 897, 4, 12, 80⟩,
  ⟨901, 900, 4, 12, 80⟩,
  ⟨901, 901, 0, 12, 70⟩,
  ⟨902, 2, 8, 8, 46⟩,
  ⟨902, 4, 8, 8, 46⟩,
  ⟨902, 128, 8, 8, 46⟩,
  ⟨902, 130, 8, 10, 72⟩,
  ⟨902, 132, 8, 10, 72⟩,
  ⟨902, 256, 8, 8, 46⟩,
  ⟨902, 258, 8, 10, 72⟩,
  ⟨902, 260, 8, 10, 72⟩,
  ⟨902, 384, 8, 10, 72⟩,
  ⟨902, 386, 8, 10, 86⟩,
  ⟨902, 388, 8, 10, 86⟩,
  ⟨902, 512, 8, 8, 46⟩,
  ⟨902, 514, 8, 10, 72⟩,
  ⟨902, 516, 8, 10, 72⟩,
  ⟨902, 640, 8, 10, 72⟩,
  ⟨902, 642, 8, 10, 86⟩,
  ⟨902, 644, 8, 10, 86⟩,
  ⟨902, 768, 8, 10, 72⟩,
  ⟨902, 770, 8, 10, 86⟩,
  ⟨902, 772, 8, 10, 86⟩,
  ⟨902, 896, 6, 12, 82⟩,
  ⟨902, 898, 6, 12, 82⟩,
  ⟨902, 900, 6, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange901Keys : erdos1011PriceS10A7L5EdgeRange901Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange901Domain 901 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange901Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange901Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange901 {R J : Nat}
    (hR : 901 ≤ R ∧ R < 903) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange901Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange901Keys erdos1011PriceS10A7L5EdgeRange901Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange901
