import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange843Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange843Table : List Erdos1011PriceWitness := [
  ⟨843, 1, 8, 6, 54⟩,
  ⟨843, 2, 8, 6, 54⟩,
  ⟨843, 8, 8, 4, 52⟩,
  ⟨843, 9, 8, 6, 86⟩,
  ⟨843, 10, 8, 6, 86⟩,
  ⟨843, 64, 8, 8, 54⟩,
  ⟨843, 65, 8, 8, 88⟩,
  ⟨843, 66, 8, 8, 88⟩,
  ⟨843, 72, 8, 8, 86⟩,
  ⟨843, 73, 8, 8, 106⟩,
  ⟨843, 74, 8, 8, 106⟩,
  ⟨843, 256, 8, 8, 54⟩,
  ⟨843, 257, 8, 8, 88⟩,
  ⟨843, 258, 8, 8, 88⟩,
  ⟨843, 264, 8, 8, 86⟩,
  ⟨843, 265, 8, 8, 106⟩,
  ⟨843, 266, 8, 8, 106⟩,
  ⟨843, 320, 6, 10, 86⟩,
  ⟨843, 321, 6, 10, 102⟩,
  ⟨843, 322, 6, 10, 102⟩,
  ⟨843, 328, 6, 10, 102⟩,
  ⟨843, 329, 6, 10, 108⟩,
  ⟨843, 330, 6, 10, 108⟩,
  ⟨843, 512, 8, 8, 54⟩,
  ⟨843, 513, 8, 8, 88⟩,
  ⟨843, 514, 8, 8, 88⟩,
  ⟨843, 520, 8, 8, 86⟩,
  ⟨843, 521, 8, 8, 106⟩,
  ⟨843, 522, 8, 8, 106⟩,
  ⟨843, 576, 6, 10, 86⟩,
  ⟨843, 577, 6, 10, 102⟩,
  ⟨843, 578, 6, 10, 102⟩,
  ⟨843, 584, 6, 10, 102⟩,
  ⟨843, 585, 6, 10, 108⟩,
  ⟨843, 586, 6, 10, 108⟩,
  ⟨843, 768, 6, 10, 86⟩,
  ⟨843, 769, 6, 10, 102⟩,
  ⟨843, 770, 6, 10, 102⟩,
  ⟨843, 776, 6, 10, 102⟩,
  ⟨843, 777, 6, 10, 108⟩,
  ⟨843, 778, 6, 10, 108⟩,
  ⟨843, 832, 4, 12, 96⟩,
  ⟨843, 833, 4, 12, 96⟩,
  ⟨843, 834, 4, 12, 96⟩,
  ⟨843, 840, 4, 12, 102⟩,
  ⟨843, 841, 4, 12, 96⟩,
  ⟨843, 842, 4, 12, 96⟩,
  ⟨844, 4, 8, 8, 46⟩,
  ⟨844, 8, 8, 8, 46⟩,
  ⟨844, 64, 8, 8, 46⟩,
  ⟨844, 68, 8, 10, 72⟩,
  ⟨844, 72, 8, 10, 72⟩,
  ⟨844, 256, 8, 8, 46⟩,
  ⟨844, 260, 8, 10, 72⟩,
  ⟨844, 264, 8, 10, 72⟩,
  ⟨844, 320, 8, 10, 72⟩,
  ⟨844, 324, 8, 10, 86⟩,
  ⟨844, 328, 8, 10, 86⟩,
  ⟨844, 512, 8, 8, 46⟩,
  ⟨844, 516, 8, 10, 72⟩,
  ⟨844, 520, 8, 10, 72⟩,
  ⟨844, 576, 8, 10, 72⟩,
  ⟨844, 580, 8, 10, 86⟩,
  ⟨844, 584, 8, 10, 86⟩,
  ⟨844, 768, 8, 10, 72⟩,
  ⟨844, 772, 8, 10, 86⟩,
  ⟨844, 776, 8, 10, 86⟩,
  ⟨844, 832, 6, 12, 82⟩,
  ⟨844, 836, 6, 12, 82⟩,
  ⟨844, 840, 6, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange843Keys : erdos1011PriceS10A7L5EdgeRange843Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange843Domain 843 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange843Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange843Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange843 {R J : Nat}
    (hR : 843 ≤ R ∧ R < 845) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange843Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange843Keys erdos1011PriceS10A7L5EdgeRange843Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange843
