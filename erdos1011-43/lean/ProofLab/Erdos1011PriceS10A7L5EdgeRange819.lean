import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange819Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange819Table : List Erdos1011PriceWitness := [
  ⟨819, 1, 8, 8, 48⟩,
  ⟨819, 2, 8, 6, 48⟩,
  ⟨819, 16, 8, 6, 48⟩,
  ⟨819, 18, 6, 8, 80⟩,
  ⟨819, 32, 8, 8, 48⟩,
  ⟨819, 33, 6, 8, 80⟩,
  ⟨819, 34, 6, 8, 80⟩,
  ⟨819, 48, 6, 8, 80⟩,
  ⟨819, 50, 6, 8, 96⟩,
  ⟨819, 256, 8, 8, 48⟩,
  ⟨819, 257, 6, 8, 80⟩,
  ⟨819, 258, 6, 8, 80⟩,
  ⟨819, 272, 6, 8, 80⟩,
  ⟨819, 274, 6, 8, 96⟩,
  ⟨819, 288, 6, 8, 80⟩,
  ⟨819, 289, 6, 10, 96⟩,
  ⟨819, 290, 6, 10, 96⟩,
  ⟨819, 304, 6, 10, 96⟩,
  ⟨819, 306, 6, 10, 102⟩,
  ⟨819, 512, 8, 8, 48⟩,
  ⟨819, 513, 6, 8, 80⟩,
  ⟨819, 514, 6, 8, 80⟩,
  ⟨819, 528, 6, 8, 80⟩,
  ⟨819, 530, 6, 8, 96⟩,
  ⟨819, 544, 6, 8, 80⟩,
  ⟨819, 545, 6, 10, 96⟩,
  ⟨819, 546, 6, 10, 96⟩,
  ⟨819, 560, 6, 10, 96⟩,
  ⟨819, 562, 6, 10, 102⟩,
  ⟨819, 768, 6, 8, 80⟩,
  ⟨819, 769, 6, 10, 96⟩,
  ⟨819, 770, 6, 10, 96⟩,
  ⟨819, 784, 6, 10, 96⟩,
  ⟨819, 786, 6, 10, 102⟩,
  ⟨819, 800, 6, 10, 96⟩,
  ⟨819, 801, 4, 12, 104⟩,
  ⟨819, 802, 6, 12, 104⟩,
  ⟨819, 816, 6, 12, 104⟩,
  ⟨819, 818, 6, 12, 100⟩,
  ⟨820, 4, 10, 6, 48⟩,
  ⟨820, 16, 10, 6, 48⟩,
  ⟨820, 20, 8, 8, 76⟩,
  ⟨820, 32, 8, 10, 50⟩,
  ⟨820, 36, 8, 10, 76⟩,
  ⟨820, 48, 8, 10, 76⟩,
  ⟨820, 52, 8, 10, 86⟩,
  ⟨820, 256, 8, 10, 50⟩,
  ⟨820, 260, 8, 10, 76⟩,
  ⟨820, 272, 8, 10, 76⟩,
  ⟨820, 276, 8, 10, 86⟩,
  ⟨820, 288, 8, 10, 76⟩,
  ⟨820, 292, 8, 10, 88⟩,
  ⟨820, 304, 8, 10, 88⟩,
  ⟨820, 308, 8, 12, 84⟩,
  ⟨820, 512, 8, 10, 50⟩,
  ⟨820, 516, 8, 10, 76⟩,
  ⟨820, 528, 8, 10, 76⟩,
  ⟨820, 532, 8, 10, 86⟩,
  ⟨820, 544, 8, 10, 76⟩,
  ⟨820, 548, 8, 10, 88⟩,
  ⟨820, 560, 8, 10, 88⟩,
  ⟨820, 564, 8, 12, 84⟩,
  ⟨820, 768, 8, 10, 76⟩,
  ⟨820, 772, 8, 10, 88⟩,
  ⟨820, 784, 8, 10, 88⟩,
  ⟨820, 788, 8, 12, 84⟩,
  ⟨820, 800, 6, 12, 80⟩,
  ⟨820, 804, 4, 12, 80⟩,
  ⟨820, 816, 4, 12, 80⟩,
  ⟨820, 820, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange819Keys : erdos1011PriceS10A7L5EdgeRange819Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange819Domain 819 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange819Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange819Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange819 {R J : Nat}
    (hR : 819 ≤ R ∧ R < 821) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange819Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange819Keys erdos1011PriceS10A7L5EdgeRange819Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange819
