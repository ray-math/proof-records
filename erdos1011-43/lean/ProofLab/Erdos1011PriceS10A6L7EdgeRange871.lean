import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange871Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange871Table : List Erdos1011PriceWitness := [
  ⟨871, 1, 6, 6, 42⟩,
  ⟨871, 2, 6, 6, 42⟩,
  ⟨871, 4, 6, 4, 42⟩,
  ⟨871, 5, 4, 6, 72⟩,
  ⟨871, 32, 6, 4, 42⟩,
  ⟨871, 33, 4, 6, 72⟩,
  ⟨871, 34, 4, 6, 72⟩,
  ⟨871, 36, 4, 6, 72⟩,
  ⟨871, 37, 4, 6, 88⟩,
  ⟨871, 64, 6, 6, 42⟩,
  ⟨871, 66, 4, 6, 72⟩,
  ⟨871, 68, 4, 6, 72⟩,
  ⟨871, 256, 6, 6, 42⟩,
  ⟨871, 257, 4, 6, 72⟩,
  ⟨871, 258, 4, 6, 72⟩,
  ⟨871, 260, 4, 6, 72⟩,
  ⟨871, 261, 4, 8, 88⟩,
  ⟨871, 288, 4, 6, 72⟩,
  ⟨871, 289, 4, 8, 88⟩,
  ⟨871, 290, 4, 8, 88⟩,
  ⟨871, 292, 4, 6, 88⟩,
  ⟨871, 293, 4, 8, 98⟩,
  ⟨871, 320, 4, 6, 72⟩,
  ⟨871, 322, 4, 8, 88⟩,
  ⟨871, 324, 4, 8, 88⟩,
  ⟨871, 512, 6, 6, 42⟩,
  ⟨871, 513, 4, 6, 72⟩,
  ⟨871, 514, 4, 6, 72⟩,
  ⟨871, 516, 4, 6, 72⟩,
  ⟨871, 517, 4, 8, 88⟩,
  ⟨871, 544, 4, 6, 72⟩,
  ⟨871, 545, 4, 8, 88⟩,
  ⟨871, 546, 4, 8, 88⟩,
  ⟨871, 548, 4, 6, 88⟩,
  ⟨871, 549, 4, 8, 98⟩,
  ⟨871, 576, 4, 6, 72⟩,
  ⟨871, 578, 4, 8, 88⟩,
  ⟨871, 580, 4, 8, 88⟩,
  ⟨871, 768, 4, 6, 72⟩,
  ⟨871, 769, 4, 8, 88⟩,
  ⟨871, 770, 4, 8, 88⟩,
  ⟨871, 772, 4, 8, 88⟩,
  ⟨871, 773, 4, 10, 100⟩,
  ⟨871, 800, 4, 8, 88⟩,
  ⟨871, 801, 4, 10, 100⟩,
  ⟨871, 802, 4, 10, 100⟩,
  ⟨871, 804, 4, 8, 98⟩,
  ⟨871, 805, 4, 10, 104⟩,
  ⟨871, 832, 4, 8, 88⟩,
  ⟨871, 834, 4, 10, 100⟩,
  ⟨871, 836, 4, 10, 100⟩,
  ⟨872, 8, 8, 6, 42⟩,
  ⟨872, 32, 8, 6, 44⟩,
  ⟨872, 40, 8, 8, 68⟩,
  ⟨872, 64, 8, 8, 44⟩,
  ⟨872, 72, 8, 8, 68⟩,
  ⟨872, 256, 8, 8, 44⟩,
  ⟨872, 264, 8, 8, 68⟩,
  ⟨872, 288, 8, 8, 70⟩,
  ⟨872, 296, 8, 10, 80⟩,
  ⟨872, 320, 8, 10, 70⟩,
  ⟨872, 328, 8, 10, 80⟩,
  ⟨872, 512, 8, 8, 44⟩,
  ⟨872, 520, 8, 8, 68⟩,
  ⟨872, 544, 8, 8, 70⟩,
  ⟨872, 552, 8, 10, 80⟩,
  ⟨872, 576, 8, 10, 70⟩,
  ⟨872, 584, 8, 10, 80⟩,
  ⟨872, 768, 6, 10, 64⟩,
  ⟨872, 776, 6, 10, 74⟩,
  ⟨872, 800, 6, 10, 74⟩,
  ⟨872, 808, 6, 10, 76⟩,
  ⟨872, 832, 6, 10, 74⟩,
  ⟨872, 840, 6, 10, 74⟩]

theorem erdos1011PriceS10A6L7EdgeRange871Keys : erdos1011PriceS10A6L7EdgeRange871Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange871Domain 871 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange871Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange871Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange871 {R J : Nat}
    (hR : 871 ≤ R ∧ R < 873) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange871Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange871Keys erdos1011PriceS10A6L7EdgeRange871Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange871
