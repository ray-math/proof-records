import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange953Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange953Table : List Erdos1011PriceWitness := [
  ⟨953, 1, 6, 2, 40⟩,
  ⟨953, 8, 6, 4, 42⟩,
  ⟨953, 9, 4, 4, 66⟩,
  ⟨953, 16, 6, 6, 42⟩,
  ⟨953, 17, 4, 6, 66⟩,
  ⟨953, 32, 6, 4, 40⟩,
  ⟨953, 33, 4, 4, 68⟩,
  ⟨953, 40, 4, 4, 68⟩,
  ⟨953, 41, 4, 6, 82⟩,
  ⟨953, 128, 6, 6, 42⟩,
  ⟨953, 129, 4, 6, 66⟩,
  ⟨953, 136, 4, 6, 66⟩,
  ⟨953, 137, 4, 6, 80⟩,
  ⟨953, 144, 4, 6, 66⟩,
  ⟨953, 145, 4, 6, 82⟩,
  ⟨953, 160, 4, 6, 66⟩,
  ⟨953, 161, 4, 6, 82⟩,
  ⟨953, 168, 4, 6, 82⟩,
  ⟨953, 169, 4, 6, 92⟩,
  ⟨953, 256, 6, 6, 42⟩,
  ⟨953, 257, 4, 6, 66⟩,
  ⟨953, 264, 4, 6, 66⟩,
  ⟨953, 265, 4, 6, 80⟩,
  ⟨953, 272, 4, 6, 66⟩,
  ⟨953, 273, 4, 6, 82⟩,
  ⟨953, 288, 4, 6, 66⟩,
  ⟨953, 289, 4, 6, 82⟩,
  ⟨953, 296, 4, 6, 82⟩,
  ⟨953, 297, 4, 6, 92⟩,
  ⟨953, 384, 4, 6, 66⟩,
  ⟨953, 385, 4, 6, 82⟩,
  ⟨953, 392, 4, 8, 82⟩,
  ⟨953, 393, 4, 8, 90⟩,
  ⟨953, 400, 4, 8, 82⟩,
  ⟨953, 401, 4, 8, 92⟩,
  ⟨953, 416, 4, 8, 82⟩,
  ⟨953, 417, 4, 8, 92⟩,
  ⟨953, 424, 4, 8, 92⟩,
  ⟨953, 425, 4, 8, 96⟩,
  ⟨953, 512, 6, 6, 42⟩,
  ⟨953, 513, 4, 6, 66⟩,
  ⟨953, 520, 4, 6, 66⟩,
  ⟨953, 521, 4, 6, 80⟩,
  ⟨953, 528, 4, 6, 66⟩,
  ⟨953, 529, 4, 6, 82⟩,
  ⟨953, 544, 4, 6, 66⟩,
  ⟨953, 545, 4, 6, 82⟩,
  ⟨953, 552, 4, 6, 82⟩,
  ⟨953, 553, 4, 6, 92⟩,
  ⟨953, 640, 4, 6, 66⟩,
  ⟨953, 641, 4, 6, 82⟩,
  ⟨953, 648, 4, 8, 82⟩,
  ⟨953, 649, 4, 8, 90⟩,
  ⟨953, 656, 4, 8, 82⟩,
  ⟨953, 657, 4, 8, 92⟩,
  ⟨953, 672, 4, 8, 82⟩,
  ⟨953, 673, 4, 8, 92⟩,
  ⟨953, 680, 4, 8, 92⟩,
  ⟨953, 681, 4, 8, 96⟩,
  ⟨953, 768, 4, 6, 66⟩,
  ⟨953, 769, 4, 6, 82⟩,
  ⟨953, 776, 4, 8, 82⟩,
  ⟨953, 777, 4, 8, 90⟩,
  ⟨953, 784, 4, 8, 82⟩,
  ⟨953, 785, 4, 8, 92⟩,
  ⟨953, 800, 4, 8, 82⟩,
  ⟨953, 801, 4, 8, 92⟩,
  ⟨953, 808, 4, 8, 92⟩,
  ⟨953, 809, 4, 8, 96⟩,
  ⟨953, 896, 3, 9, 82⟩,
  ⟨953, 897, 3, 9, 91⟩,
  ⟨953, 904, 2, 10, 90⟩,
  ⟨953, 905, 2, 10, 90⟩,
  ⟨953, 912, 2, 10, 86⟩,
  ⟨953, 913, 2, 10, 90⟩,
  ⟨953, 928, 2, 10, 90⟩,
  ⟨953, 929, 2, 10, 94⟩,
  ⟨953, 936, 2, 10, 92⟩,
  ⟨953, 937, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange953Keys : erdos1011PriceS10A6L7EdgeRange953Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange953Domain 953 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange953Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange953Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange953 {R J : Nat}
    (hR : 953 ≤ R ∧ R < 954) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange953Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange953Keys erdos1011PriceS10A6L7EdgeRange953Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange953
