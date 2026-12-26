import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange889Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange889Table : List Erdos1011PriceWitness := [
  ⟨889, 1, 6, 4, 42⟩,
  ⟨889, 8, 6, 4, 42⟩,
  ⟨889, 9, 4, 6, 72⟩,
  ⟨889, 16, 6, 6, 42⟩,
  ⟨889, 32, 6, 6, 42⟩,
  ⟨889, 33, 4, 6, 72⟩,
  ⟨889, 40, 4, 6, 72⟩,
  ⟨889, 41, 4, 6, 88⟩,
  ⟨889, 48, 4, 6, 72⟩,
  ⟨889, 64, 6, 6, 42⟩,
  ⟨889, 65, 4, 6, 72⟩,
  ⟨889, 72, 4, 6, 72⟩,
  ⟨889, 73, 4, 6, 88⟩,
  ⟨889, 80, 4, 6, 72⟩,
  ⟨889, 96, 4, 6, 72⟩,
  ⟨889, 97, 4, 8, 88⟩,
  ⟨889, 104, 4, 8, 88⟩,
  ⟨889, 105, 4, 8, 98⟩,
  ⟨889, 112, 4, 8, 88⟩,
  ⟨889, 256, 6, 6, 42⟩,
  ⟨889, 257, 4, 6, 72⟩,
  ⟨889, 264, 4, 6, 72⟩,
  ⟨889, 265, 4, 6, 88⟩,
  ⟨889, 272, 4, 6, 72⟩,
  ⟨889, 288, 4, 6, 72⟩,
  ⟨889, 289, 4, 8, 88⟩,
  ⟨889, 296, 4, 8, 88⟩,
  ⟨889, 297, 4, 8, 98⟩,
  ⟨889, 304, 4, 8, 88⟩,
  ⟨889, 320, 4, 6, 72⟩,
  ⟨889, 321, 4, 8, 88⟩,
  ⟨889, 328, 4, 8, 88⟩,
  ⟨889, 329, 4, 8, 98⟩,
  ⟨889, 336, 4, 8, 88⟩,
  ⟨889, 352, 4, 8, 88⟩,
  ⟨889, 353, 4, 10, 100⟩,
  ⟨889, 360, 4, 10, 100⟩,
  ⟨889, 361, 4, 10, 104⟩,
  ⟨889, 368, 4, 10, 100⟩,
  ⟨889, 512, 6, 6, 42⟩,
  ⟨889, 513, 4, 6, 72⟩,
  ⟨889, 520, 4, 6, 72⟩,
  ⟨889, 521, 4, 6, 88⟩,
  ⟨889, 528, 4, 6, 72⟩,
  ⟨889, 544, 4, 6, 72⟩,
  ⟨889, 545, 4, 8, 88⟩,
  ⟨889, 552, 4, 8, 88⟩,
  ⟨889, 553, 4, 8, 98⟩,
  ⟨889, 560, 4, 8, 88⟩,
  ⟨889, 576, 4, 6, 72⟩,
  ⟨889, 577, 4, 8, 88⟩,
  ⟨889, 584, 4, 8, 88⟩,
  ⟨889, 585, 4, 8, 98⟩,
  ⟨889, 592, 4, 8, 88⟩,
  ⟨889, 608, 4, 8, 88⟩,
  ⟨889, 609, 4, 10, 100⟩,
  ⟨889, 616, 4, 10, 100⟩,
  ⟨889, 617, 4, 10, 104⟩,
  ⟨889, 624, 4, 10, 100⟩,
  ⟨889, 768, 4, 6, 72⟩,
  ⟨889, 769, 4, 8, 88⟩,
  ⟨889, 776, 4, 8, 88⟩,
  ⟨889, 777, 4, 8, 98⟩,
  ⟨889, 784, 4, 8, 88⟩,
  ⟨889, 800, 4, 8, 88⟩,
  ⟨889, 801, 4, 10, 100⟩,
  ⟨889, 808, 4, 10, 100⟩,
  ⟨889, 809, 4, 10, 104⟩,
  ⟨889, 816, 4, 10, 100⟩,
  ⟨889, 832, 4, 8, 88⟩,
  ⟨889, 833, 4, 10, 100⟩,
  ⟨889, 840, 4, 10, 100⟩,
  ⟨889, 841, 4, 10, 104⟩,
  ⟨889, 848, 4, 10, 100⟩,
  ⟨889, 864, 4, 10, 100⟩,
  ⟨889, 865, 2, 12, 104⟩,
  ⟨889, 872, 2, 12, 104⟩,
  ⟨889, 873, 2, 12, 104⟩,
  ⟨889, 880, 2, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange889Keys : erdos1011PriceS10A7L5EdgeRange889Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange889Domain 889 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange889Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange889Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange889 {R J : Nat}
    (hR : 889 ≤ R ∧ R < 890) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange889Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange889Keys erdos1011PriceS10A7L5EdgeRange889Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange889
