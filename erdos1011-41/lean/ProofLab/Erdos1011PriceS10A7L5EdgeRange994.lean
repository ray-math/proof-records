import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange994Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange994Table : List Erdos1011PriceWitness := [
  ⟨994, 2, 6, 4, 34⟩,
  ⟨994, 32, 6, 6, 36⟩,
  ⟨994, 34, 6, 6, 60⟩,
  ⟨994, 64, 6, 6, 36⟩,
  ⟨994, 66, 6, 6, 60⟩,
  ⟨994, 96, 6, 8, 64⟩,
  ⟨994, 98, 4, 8, 78⟩,
  ⟨994, 128, 6, 6, 36⟩,
  ⟨994, 130, 6, 6, 60⟩,
  ⟨994, 160, 6, 8, 64⟩,
  ⟨994, 162, 4, 8, 78⟩,
  ⟨994, 192, 6, 8, 64⟩,
  ⟨994, 194, 4, 8, 78⟩,
  ⟨994, 224, 4, 8, 78⟩,
  ⟨994, 226, 4, 10, 84⟩,
  ⟨994, 256, 6, 6, 36⟩,
  ⟨994, 258, 6, 6, 60⟩,
  ⟨994, 288, 6, 8, 64⟩,
  ⟨994, 290, 4, 8, 78⟩,
  ⟨994, 320, 6, 8, 64⟩,
  ⟨994, 322, 4, 8, 78⟩,
  ⟨994, 352, 4, 8, 78⟩,
  ⟨994, 354, 4, 10, 84⟩,
  ⟨994, 384, 6, 8, 64⟩,
  ⟨994, 386, 4, 8, 78⟩,
  ⟨994, 416, 4, 8, 78⟩,
  ⟨994, 418, 4, 10, 84⟩,
  ⟨994, 448, 4, 8, 78⟩,
  ⟨994, 450, 4, 10, 84⟩,
  ⟨994, 480, 4, 10, 84⟩,
  ⟨994, 482, 4, 10, 86⟩,
  ⟨994, 512, 6, 6, 36⟩,
  ⟨994, 514, 6, 6, 60⟩,
  ⟨994, 544, 6, 8, 64⟩,
  ⟨994, 546, 4, 8, 78⟩,
  ⟨994, 576, 6, 8, 64⟩,
  ⟨994, 578, 4, 8, 78⟩,
  ⟨994, 608, 4, 8, 78⟩,
  ⟨994, 610, 4, 10, 84⟩,
  ⟨994, 640, 6, 8, 64⟩,
  ⟨994, 642, 4, 8, 78⟩,
  ⟨994, 672, 4, 8, 78⟩,
  ⟨994, 674, 4, 10, 84⟩,
  ⟨994, 704, 4, 8, 78⟩,
  ⟨994, 706, 4, 10, 84⟩,
  ⟨994, 736, 4, 10, 84⟩,
  ⟨994, 738, 4, 10, 86⟩,
  ⟨994, 768, 6, 8, 64⟩,
  ⟨994, 770, 4, 8, 78⟩,
  ⟨994, 800, 4, 8, 78⟩,
  ⟨994, 802, 4, 10, 84⟩,
  ⟨994, 832, 4, 8, 78⟩,
  ⟨994, 834, 4, 10, 84⟩,
  ⟨994, 864, 4, 10, 84⟩,
  ⟨994, 866, 4, 10, 86⟩,
  ⟨994, 896, 4, 8, 78⟩,
  ⟨994, 898, 4, 10, 84⟩,
  ⟨994, 928, 4, 10, 84⟩,
  ⟨994, 930, 4, 10, 86⟩,
  ⟨994, 960, 4, 10, 84⟩,
  ⟨994, 962, 4, 10, 86⟩,
  ⟨994, 992, 0, 12, 80⟩,
  ⟨994, 994, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange994Keys : erdos1011PriceS10A7L5EdgeRange994Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange994Domain 994 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange994Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange994Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange994 {R J : Nat}
    (hR : 994 ≤ R ∧ R < 995) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange994Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange994Keys erdos1011PriceS10A7L5EdgeRange994Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange994
