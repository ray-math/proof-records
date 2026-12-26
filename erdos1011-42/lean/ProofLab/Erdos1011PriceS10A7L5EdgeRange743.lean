import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange743Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange743Table : List Erdos1011PriceWitness := [
  ⟨743, 1, 6, 4, 42⟩,
  ⟨743, 2, 6, 6, 42⟩,
  ⟨743, 4, 6, 4, 42⟩,
  ⟨743, 5, 4, 6, 72⟩,
  ⟨743, 32, 6, 6, 42⟩,
  ⟨743, 33, 4, 6, 72⟩,
  ⟨743, 34, 4, 6, 72⟩,
  ⟨743, 36, 4, 6, 72⟩,
  ⟨743, 37, 4, 6, 88⟩,
  ⟨743, 64, 6, 6, 42⟩,
  ⟨743, 65, 4, 6, 72⟩,
  ⟨743, 66, 4, 6, 72⟩,
  ⟨743, 68, 4, 6, 72⟩,
  ⟨743, 69, 4, 6, 88⟩,
  ⟨743, 96, 4, 6, 72⟩,
  ⟨743, 97, 4, 8, 88⟩,
  ⟨743, 98, 4, 8, 88⟩,
  ⟨743, 100, 4, 8, 88⟩,
  ⟨743, 101, 4, 8, 98⟩,
  ⟨743, 128, 6, 6, 42⟩,
  ⟨743, 129, 4, 6, 72⟩,
  ⟨743, 130, 4, 6, 72⟩,
  ⟨743, 132, 4, 6, 72⟩,
  ⟨743, 133, 4, 6, 88⟩,
  ⟨743, 160, 4, 6, 72⟩,
  ⟨743, 161, 4, 8, 88⟩,
  ⟨743, 162, 4, 8, 88⟩,
  ⟨743, 164, 4, 8, 88⟩,
  ⟨743, 165, 4, 8, 98⟩,
  ⟨743, 192, 4, 6, 72⟩,
  ⟨743, 193, 4, 8, 88⟩,
  ⟨743, 194, 4, 8, 88⟩,
  ⟨743, 196, 4, 8, 88⟩,
  ⟨743, 197, 4, 8, 98⟩,
  ⟨743, 224, 4, 8, 88⟩,
  ⟨743, 225, 4, 10, 100⟩,
  ⟨743, 226, 4, 10, 100⟩,
  ⟨743, 228, 4, 10, 100⟩,
  ⟨743, 229, 4, 10, 104⟩,
  ⟨743, 512, 6, 6, 42⟩,
  ⟨743, 513, 4, 6, 72⟩,
  ⟨743, 514, 4, 6, 72⟩,
  ⟨743, 516, 4, 6, 72⟩,
  ⟨743, 517, 4, 6, 88⟩,
  ⟨743, 544, 4, 6, 72⟩,
  ⟨743, 545, 4, 8, 88⟩,
  ⟨743, 546, 4, 8, 88⟩,
  ⟨743, 548, 4, 8, 88⟩,
  ⟨743, 549, 4, 8, 98⟩,
  ⟨743, 576, 4, 6, 72⟩,
  ⟨743, 577, 4, 8, 88⟩,
  ⟨743, 578, 4, 8, 88⟩,
  ⟨743, 580, 4, 8, 88⟩,
  ⟨743, 581, 4, 8, 98⟩,
  ⟨743, 608, 4, 8, 88⟩,
  ⟨743, 609, 4, 10, 100⟩,
  ⟨743, 610, 4, 10, 100⟩,
  ⟨743, 612, 4, 10, 100⟩,
  ⟨743, 613, 4, 10, 104⟩,
  ⟨743, 640, 4, 6, 72⟩,
  ⟨743, 641, 4, 8, 88⟩,
  ⟨743, 642, 4, 8, 88⟩,
  ⟨743, 644, 4, 8, 88⟩,
  ⟨743, 645, 4, 8, 98⟩,
  ⟨743, 672, 4, 8, 88⟩,
  ⟨743, 673, 4, 10, 100⟩,
  ⟨743, 674, 4, 10, 100⟩,
  ⟨743, 676, 4, 10, 100⟩,
  ⟨743, 677, 4, 10, 104⟩,
  ⟨743, 704, 4, 8, 88⟩,
  ⟨743, 705, 4, 10, 100⟩,
  ⟨743, 706, 4, 10, 100⟩,
  ⟨743, 708, 4, 10, 100⟩,
  ⟨743, 709, 4, 10, 104⟩,
  ⟨743, 736, 4, 10, 100⟩,
  ⟨743, 737, 2, 12, 104⟩,
  ⟨743, 738, 2, 12, 102⟩,
  ⟨743, 740, 2, 12, 104⟩,
  ⟨743, 741, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange743Keys : erdos1011PriceS10A7L5EdgeRange743Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange743Domain 743 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange743Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange743Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange743 {R J : Nat}
    (hR : 743 ≤ R ∧ R < 744) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange743Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange743Keys erdos1011PriceS10A7L5EdgeRange743Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange743
