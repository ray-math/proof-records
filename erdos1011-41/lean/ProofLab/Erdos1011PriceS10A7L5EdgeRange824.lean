import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange824Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange824Table : List Erdos1011PriceWitness := [
  ⟨824, 8, 8, 8, 46⟩,
  ⟨824, 16, 8, 8, 46⟩,
  ⟨824, 32, 8, 8, 46⟩,
  ⟨824, 40, 8, 10, 72⟩,
  ⟨824, 48, 8, 10, 72⟩,
  ⟨824, 256, 8, 8, 46⟩,
  ⟨824, 264, 8, 10, 72⟩,
  ⟨824, 272, 8, 10, 72⟩,
  ⟨824, 288, 8, 10, 72⟩,
  ⟨824, 296, 8, 10, 86⟩,
  ⟨824, 304, 8, 10, 86⟩,
  ⟨824, 512, 8, 8, 46⟩,
  ⟨824, 520, 8, 10, 72⟩,
  ⟨824, 528, 8, 10, 72⟩,
  ⟨824, 544, 8, 10, 72⟩,
  ⟨824, 552, 8, 10, 86⟩,
  ⟨824, 560, 8, 10, 86⟩,
  ⟨824, 768, 8, 10, 72⟩,
  ⟨824, 776, 8, 10, 86⟩,
  ⟨824, 784, 8, 10, 86⟩,
  ⟨824, 800, 6, 12, 82⟩,
  ⟨824, 808, 6, 12, 82⟩,
  ⟨824, 816, 6, 12, 82⟩,
  ⟨825, 1, 8, 6, 48⟩,
  ⟨825, 8, 8, 6, 48⟩,
  ⟨825, 9, 6, 8, 80⟩,
  ⟨825, 16, 8, 8, 48⟩,
  ⟨825, 32, 8, 8, 48⟩,
  ⟨825, 33, 6, 8, 80⟩,
  ⟨825, 40, 6, 8, 80⟩,
  ⟨825, 41, 6, 8, 96⟩,
  ⟨825, 48, 6, 8, 80⟩,
  ⟨825, 256, 8, 8, 48⟩,
  ⟨825, 257, 6, 8, 80⟩,
  ⟨825, 264, 6, 8, 80⟩,
  ⟨825, 265, 6, 8, 96⟩,
  ⟨825, 272, 6, 8, 80⟩,
  ⟨825, 288, 6, 8, 80⟩,
  ⟨825, 289, 6, 10, 96⟩,
  ⟨825, 296, 6, 10, 96⟩,
  ⟨825, 297, 6, 10, 102⟩,
  ⟨825, 304, 6, 10, 96⟩,
  ⟨825, 512, 8, 8, 48⟩,
  ⟨825, 513, 6, 8, 80⟩,
  ⟨825, 520, 6, 8, 80⟩,
  ⟨825, 521, 6, 8, 96⟩,
  ⟨825, 528, 6, 8, 80⟩,
  ⟨825, 544, 6, 8, 80⟩,
  ⟨825, 545, 6, 10, 96⟩,
  ⟨825, 552, 6, 10, 96⟩,
  ⟨825, 553, 6, 10, 102⟩,
  ⟨825, 560, 6, 10, 96⟩,
  ⟨825, 768, 6, 8, 80⟩,
  ⟨825, 769, 6, 10, 96⟩,
  ⟨825, 776, 6, 10, 96⟩,
  ⟨825, 777, 6, 10, 102⟩,
  ⟨825, 784, 6, 10, 96⟩,
  ⟨825, 800, 6, 10, 96⟩,
  ⟨825, 801, 6, 12, 104⟩,
  ⟨825, 808, 6, 12, 104⟩,
  ⟨825, 809, 6, 12, 100⟩,
  ⟨825, 816, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange824Keys : erdos1011PriceS10A7L5EdgeRange824Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange824Domain 824 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange824Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange824Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange824 {R J : Nat}
    (hR : 824 ≤ R ∧ R < 826) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange824Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange824Keys erdos1011PriceS10A7L5EdgeRange824Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange824
