import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange926Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange926Table : List Erdos1011PriceWitness := [
  ⟨926, 2, 4, 4, 38⟩,
  ⟨926, 4, 4, 4, 38⟩,
  ⟨926, 8, 4, 4, 38⟩,
  ⟨926, 10, 4, 6, 60⟩,
  ⟨926, 16, 4, 4, 38⟩,
  ⟨926, 18, 4, 4, 60⟩,
  ⟨926, 20, 4, 6, 60⟩,
  ⟨926, 128, 4, 4, 38⟩,
  ⟨926, 130, 4, 6, 60⟩,
  ⟨926, 132, 4, 6, 60⟩,
  ⟨926, 136, 4, 6, 60⟩,
  ⟨926, 138, 4, 6, 78⟩,
  ⟨926, 144, 4, 6, 60⟩,
  ⟨926, 146, 4, 6, 76⟩,
  ⟨926, 148, 4, 6, 78⟩,
  ⟨926, 256, 4, 4, 38⟩,
  ⟨926, 258, 4, 6, 60⟩,
  ⟨926, 260, 4, 6, 60⟩,
  ⟨926, 264, 4, 6, 60⟩,
  ⟨926, 266, 4, 6, 78⟩,
  ⟨926, 272, 4, 6, 60⟩,
  ⟨926, 274, 4, 6, 76⟩,
  ⟨926, 276, 4, 6, 78⟩,
  ⟨926, 384, 4, 6, 60⟩,
  ⟨926, 386, 4, 6, 78⟩,
  ⟨926, 388, 4, 8, 78⟩,
  ⟨926, 392, 4, 8, 78⟩,
  ⟨926, 394, 4, 8, 90⟩,
  ⟨926, 400, 4, 6, 78⟩,
  ⟨926, 402, 4, 8, 88⟩,
  ⟨926, 404, 4, 8, 90⟩,
  ⟨926, 512, 4, 4, 38⟩,
  ⟨926, 514, 4, 6, 60⟩,
  ⟨926, 516, 4, 6, 60⟩,
  ⟨926, 520, 4, 6, 60⟩,
  ⟨926, 522, 4, 6, 78⟩,
  ⟨926, 528, 4, 6, 60⟩,
  ⟨926, 530, 4, 6, 76⟩,
  ⟨926, 532, 4, 6, 78⟩,
  ⟨926, 640, 4, 6, 60⟩,
  ⟨926, 642, 4, 6, 78⟩,
  ⟨926, 644, 4, 8, 78⟩,
  ⟨926, 648, 4, 8, 78⟩,
  ⟨926, 650, 4, 8, 90⟩,
  ⟨926, 656, 4, 6, 78⟩,
  ⟨926, 658, 4, 8, 88⟩,
  ⟨926, 660, 4, 8, 90⟩,
  ⟨926, 768, 4, 6, 60⟩,
  ⟨926, 770, 4, 6, 78⟩,
  ⟨926, 772, 4, 8, 78⟩,
  ⟨926, 776, 4, 8, 78⟩,
  ⟨926, 778, 4, 8, 90⟩,
  ⟨926, 784, 4, 6, 78⟩,
  ⟨926, 786, 4, 8, 88⟩,
  ⟨926, 788, 4, 8, 90⟩,
  ⟨926, 896, 4, 8, 78⟩,
  ⟨926, 898, 3, 9, 89⟩,
  ⟨926, 900, 3, 10, 88⟩,
  ⟨926, 904, 3, 10, 88⟩,
  ⟨926, 906, 2, 10, 94⟩,
  ⟨926, 912, 3, 9, 89⟩,
  ⟨926, 914, 2, 10, 92⟩,
  ⟨926, 916, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange926Keys : erdos1011PriceS10A6L7EdgeRange926Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange926Domain 926 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange926Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange926Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange926 {R J : Nat}
    (hR : 926 ≤ R ∧ R < 927) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange926Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange926Keys erdos1011PriceS10A6L7EdgeRange926Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange926
