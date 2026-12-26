import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range994Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range994Table : List Erdos1011PriceWitness := [
  ⟨994, 2, 6, 4, 40⟩,
  ⟨994, 32, 6, 6, 42⟩,
  ⟨994, 34, 6, 6, 66⟩,
  ⟨994, 64, 6, 4, 42⟩,
  ⟨994, 66, 6, 6, 66⟩,
  ⟨994, 128, 6, 6, 42⟩,
  ⟨994, 130, 6, 6, 66⟩,
  ⟨994, 160, 6, 8, 68⟩,
  ⟨994, 162, 6, 8, 82⟩,
  ⟨994, 192, 6, 6, 68⟩,
  ⟨994, 194, 6, 8, 82⟩,
  ⟨994, 256, 6, 6, 42⟩,
  ⟨994, 258, 6, 6, 66⟩,
  ⟨994, 288, 6, 8, 68⟩,
  ⟨994, 290, 6, 8, 82⟩,
  ⟨994, 320, 6, 6, 68⟩,
  ⟨994, 322, 6, 8, 82⟩,
  ⟨994, 384, 4, 8, 68⟩,
  ⟨994, 386, 4, 8, 80⟩,
  ⟨994, 416, 4, 8, 80⟩,
  ⟨994, 418, 4, 8, 86⟩,
  ⟨994, 448, 4, 8, 80⟩,
  ⟨994, 450, 4, 8, 88⟩,
  ⟨994, 512, 6, 6, 42⟩,
  ⟨994, 514, 6, 6, 66⟩,
  ⟨994, 544, 6, 8, 68⟩,
  ⟨994, 546, 6, 8, 82⟩,
  ⟨994, 576, 6, 6, 68⟩,
  ⟨994, 578, 6, 8, 82⟩,
  ⟨994, 640, 4, 8, 68⟩,
  ⟨994, 642, 4, 8, 80⟩,
  ⟨994, 672, 4, 8, 80⟩,
  ⟨994, 674, 4, 8, 86⟩,
  ⟨994, 704, 4, 8, 80⟩,
  ⟨994, 706, 4, 8, 88⟩,
  ⟨994, 768, 4, 8, 68⟩,
  ⟨994, 770, 4, 8, 80⟩,
  ⟨994, 800, 4, 8, 80⟩,
  ⟨994, 802, 4, 8, 86⟩,
  ⟨994, 832, 4, 8, 80⟩,
  ⟨994, 834, 4, 8, 88⟩,
  ⟨994, 896, 4, 10, 72⟩,
  ⟨994, 898, 4, 10, 78⟩,
  ⟨994, 928, 3, 10, 72⟩,
  ⟨994, 930, 0, 10, 70⟩,
  ⟨994, 960, 3, 10, 75⟩,
  ⟨994, 962, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range994Keys : erdos1011PriceS10A5L7Range994Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range994Domain 994 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range994Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range994Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range994 {R J : Nat}
    (hR : 994 ≤ R ∧ R < 995) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range994Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range994Keys erdos1011PriceS10A5L7Range994Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range994
