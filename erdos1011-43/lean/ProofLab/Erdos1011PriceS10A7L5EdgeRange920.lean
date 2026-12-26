import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange920Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange920Table : List Erdos1011PriceWitness := [
  ⟨920, 8, 8, 8, 46⟩,
  ⟨920, 16, 8, 8, 46⟩,
  ⟨920, 128, 8, 8, 46⟩,
  ⟨920, 136, 8, 10, 72⟩,
  ⟨920, 144, 8, 10, 72⟩,
  ⟨920, 256, 8, 8, 46⟩,
  ⟨920, 264, 8, 10, 72⟩,
  ⟨920, 272, 8, 10, 72⟩,
  ⟨920, 384, 8, 10, 72⟩,
  ⟨920, 392, 8, 10, 86⟩,
  ⟨920, 400, 8, 10, 86⟩,
  ⟨920, 512, 8, 8, 46⟩,
  ⟨920, 520, 8, 10, 72⟩,
  ⟨920, 528, 8, 10, 72⟩,
  ⟨920, 640, 8, 10, 72⟩,
  ⟨920, 648, 8, 10, 86⟩,
  ⟨920, 656, 8, 10, 86⟩,
  ⟨920, 768, 8, 10, 72⟩,
  ⟨920, 776, 8, 10, 86⟩,
  ⟨920, 784, 8, 10, 86⟩,
  ⟨920, 896, 6, 12, 82⟩,
  ⟨920, 904, 6, 12, 82⟩,
  ⟨920, 912, 6, 12, 82⟩,
  ⟨921, 1, 8, 6, 48⟩,
  ⟨921, 8, 8, 6, 48⟩,
  ⟨921, 9, 6, 8, 80⟩,
  ⟨921, 16, 8, 8, 48⟩,
  ⟨921, 128, 8, 8, 48⟩,
  ⟨921, 129, 6, 8, 80⟩,
  ⟨921, 136, 6, 8, 80⟩,
  ⟨921, 137, 6, 8, 96⟩,
  ⟨921, 144, 6, 8, 80⟩,
  ⟨921, 256, 8, 8, 48⟩,
  ⟨921, 257, 6, 8, 80⟩,
  ⟨921, 264, 6, 8, 80⟩,
  ⟨921, 265, 6, 8, 96⟩,
  ⟨921, 272, 6, 8, 80⟩,
  ⟨921, 384, 6, 8, 80⟩,
  ⟨921, 385, 6, 10, 96⟩,
  ⟨921, 392, 6, 10, 96⟩,
  ⟨921, 393, 6, 10, 102⟩,
  ⟨921, 400, 6, 10, 96⟩,
  ⟨921, 512, 8, 8, 48⟩,
  ⟨921, 513, 6, 8, 80⟩,
  ⟨921, 520, 6, 8, 80⟩,
  ⟨921, 521, 6, 8, 96⟩,
  ⟨921, 528, 6, 8, 80⟩,
  ⟨921, 640, 6, 8, 80⟩,
  ⟨921, 641, 6, 10, 96⟩,
  ⟨921, 648, 6, 10, 96⟩,
  ⟨921, 649, 6, 10, 102⟩,
  ⟨921, 656, 6, 10, 96⟩,
  ⟨921, 768, 6, 8, 80⟩,
  ⟨921, 769, 6, 10, 96⟩,
  ⟨921, 776, 6, 10, 96⟩,
  ⟨921, 777, 6, 10, 102⟩,
  ⟨921, 784, 6, 10, 96⟩,
  ⟨921, 896, 6, 10, 96⟩,
  ⟨921, 897, 6, 12, 104⟩,
  ⟨921, 904, 6, 12, 104⟩,
  ⟨921, 905, 6, 12, 100⟩,
  ⟨921, 912, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange920Keys : erdos1011PriceS10A7L5EdgeRange920Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange920Domain 920 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange920Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange920Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange920 {R J : Nat}
    (hR : 920 ≤ R ∧ R < 922) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange920Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange920Keys erdos1011PriceS10A7L5EdgeRange920Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange920
