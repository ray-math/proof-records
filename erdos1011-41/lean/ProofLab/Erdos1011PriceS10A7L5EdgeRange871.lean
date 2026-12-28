import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange871Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange871Table : List Erdos1011PriceWitness := [
  ⟨871, 1, 6, 4, 42⟩,
  ⟨871, 2, 6, 6, 42⟩,
  ⟨871, 4, 6, 4, 42⟩,
  ⟨871, 5, 4, 6, 72⟩,
  ⟨871, 32, 6, 6, 42⟩,
  ⟨871, 33, 4, 6, 72⟩,
  ⟨871, 34, 4, 6, 72⟩,
  ⟨871, 36, 4, 6, 72⟩,
  ⟨871, 37, 4, 6, 88⟩,
  ⟨871, 64, 6, 6, 42⟩,
  ⟨871, 65, 4, 6, 72⟩,
  ⟨871, 66, 4, 6, 72⟩,
  ⟨871, 68, 4, 6, 72⟩,
  ⟨871, 69, 4, 6, 88⟩,
  ⟨871, 96, 4, 6, 72⟩,
  ⟨871, 97, 4, 8, 88⟩,
  ⟨871, 98, 4, 8, 88⟩,
  ⟨871, 100, 4, 8, 88⟩,
  ⟨871, 101, 4, 8, 98⟩,
  ⟨871, 256, 6, 6, 42⟩,
  ⟨871, 257, 4, 6, 72⟩,
  ⟨871, 258, 4, 6, 72⟩,
  ⟨871, 260, 4, 6, 72⟩,
  ⟨871, 261, 4, 6, 88⟩,
  ⟨871, 288, 4, 6, 72⟩,
  ⟨871, 289, 4, 8, 88⟩,
  ⟨871, 290, 4, 8, 88⟩,
  ⟨871, 292, 4, 8, 88⟩,
  ⟨871, 293, 4, 8, 98⟩,
  ⟨871, 320, 4, 6, 72⟩,
  ⟨871, 321, 4, 8, 88⟩,
  ⟨871, 322, 4, 8, 88⟩,
  ⟨871, 324, 4, 8, 88⟩,
  ⟨871, 325, 4, 8, 98⟩,
  ⟨871, 352, 4, 8, 88⟩,
  ⟨871, 353, 4, 10, 100⟩,
  ⟨871, 354, 4, 10, 100⟩,
  ⟨871, 356, 4, 10, 100⟩,
  ⟨871, 357, 4, 10, 104⟩,
  ⟨871, 512, 6, 6, 42⟩,
  ⟨871, 513, 4, 6, 72⟩,
  ⟨871, 514, 4, 6, 72⟩,
  ⟨871, 516, 4, 6, 72⟩,
  ⟨871, 517, 4, 6, 88⟩,
  ⟨871, 544, 4, 6, 72⟩,
  ⟨871, 545, 4, 8, 88⟩,
  ⟨871, 546, 4, 8, 88⟩,
  ⟨871, 548, 4, 8, 88⟩,
  ⟨871, 549, 4, 8, 98⟩,
  ⟨871, 576, 4, 6, 72⟩,
  ⟨871, 577, 4, 8, 88⟩,
  ⟨871, 578, 4, 8, 88⟩,
  ⟨871, 580, 4, 8, 88⟩,
  ⟨871, 581, 4, 8, 98⟩,
  ⟨871, 608, 4, 8, 88⟩,
  ⟨871, 609, 4, 10, 100⟩,
  ⟨871, 610, 4, 10, 100⟩,
  ⟨871, 612, 4, 10, 100⟩,
  ⟨871, 613, 4, 10, 104⟩,
  ⟨871, 768, 4, 6, 72⟩,
  ⟨871, 769, 4, 8, 88⟩,
  ⟨871, 770, 4, 8, 88⟩,
  ⟨871, 772, 4, 8, 88⟩,
  ⟨871, 773, 4, 8, 98⟩,
  ⟨871, 800, 4, 8, 88⟩,
  ⟨871, 801, 4, 10, 100⟩,
  ⟨871, 802, 4, 10, 100⟩,
  ⟨871, 804, 4, 10, 100⟩,
  ⟨871, 805, 4, 10, 104⟩,
  ⟨871, 832, 4, 8, 88⟩,
  ⟨871, 833, 4, 10, 100⟩,
  ⟨871, 834, 4, 10, 100⟩,
  ⟨871, 836, 4, 10, 100⟩,
  ⟨871, 837, 4, 10, 104⟩,
  ⟨871, 864, 4, 10, 100⟩,
  ⟨871, 865, 2, 12, 104⟩,
  ⟨871, 866, 2, 12, 102⟩,
  ⟨871, 868, 2, 12, 104⟩,
  ⟨871, 869, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange871Keys : erdos1011PriceS10A7L5EdgeRange871Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange871Domain 871 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange871Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange871Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange871 {R J : Nat}
    (hR : 871 ≤ R ∧ R < 872) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange871Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange871Keys erdos1011PriceS10A7L5EdgeRange871Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange871
