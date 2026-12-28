import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange822Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange822Table : List Erdos1011PriceWitness := [
  ⟨822, 2, 8, 6, 54⟩,
  ⟨822, 4, 8, 6, 54⟩,
  ⟨822, 16, 8, 4, 52⟩,
  ⟨822, 18, 8, 6, 86⟩,
  ⟨822, 20, 8, 6, 86⟩,
  ⟨822, 32, 8, 8, 54⟩,
  ⟨822, 34, 8, 8, 88⟩,
  ⟨822, 36, 8, 8, 88⟩,
  ⟨822, 48, 8, 8, 86⟩,
  ⟨822, 50, 8, 8, 106⟩,
  ⟨822, 52, 8, 8, 106⟩,
  ⟨822, 256, 8, 8, 54⟩,
  ⟨822, 258, 8, 8, 88⟩,
  ⟨822, 260, 8, 8, 88⟩,
  ⟨822, 272, 8, 8, 86⟩,
  ⟨822, 274, 8, 8, 106⟩,
  ⟨822, 276, 8, 8, 106⟩,
  ⟨822, 288, 6, 10, 86⟩,
  ⟨822, 290, 6, 10, 102⟩,
  ⟨822, 292, 6, 10, 102⟩,
  ⟨822, 304, 6, 10, 102⟩,
  ⟨822, 306, 6, 10, 108⟩,
  ⟨822, 308, 6, 10, 108⟩,
  ⟨822, 512, 8, 8, 54⟩,
  ⟨822, 514, 8, 8, 88⟩,
  ⟨822, 516, 8, 8, 88⟩,
  ⟨822, 528, 8, 8, 86⟩,
  ⟨822, 530, 8, 8, 106⟩,
  ⟨822, 532, 8, 8, 106⟩,
  ⟨822, 544, 6, 10, 86⟩,
  ⟨822, 546, 6, 10, 102⟩,
  ⟨822, 548, 6, 10, 102⟩,
  ⟨822, 560, 6, 10, 102⟩,
  ⟨822, 562, 6, 10, 108⟩,
  ⟨822, 564, 6, 10, 108⟩,
  ⟨822, 768, 6, 10, 86⟩,
  ⟨822, 770, 6, 10, 102⟩,
  ⟨822, 772, 6, 10, 102⟩,
  ⟨822, 784, 6, 10, 102⟩,
  ⟨822, 786, 6, 10, 108⟩,
  ⟨822, 788, 6, 10, 108⟩,
  ⟨822, 800, 4, 12, 96⟩,
  ⟨822, 802, 4, 12, 96⟩,
  ⟨822, 804, 4, 12, 96⟩,
  ⟨822, 816, 4, 12, 102⟩,
  ⟨822, 818, 4, 12, 96⟩,
  ⟨822, 820, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange822Keys : erdos1011PriceS10A7L5EdgeRange822Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange822Domain 822 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange822Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange822Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange822 {R J : Nat}
    (hR : 822 ≤ R ∧ R < 823) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange822Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange822Keys erdos1011PriceS10A7L5EdgeRange822Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange822
