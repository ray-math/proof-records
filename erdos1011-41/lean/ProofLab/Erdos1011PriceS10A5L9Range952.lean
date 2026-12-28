import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range952Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range952Table : List Erdos1011PriceWitness := [
  ⟨952, 8, 6, 6, 40⟩,
  ⟨952, 16, 6, 6, 40⟩,
  ⟨952, 32, 6, 4, 40⟩,
  ⟨952, 40, 6, 6, 64⟩,
  ⟨952, 128, 6, 4, 40⟩,
  ⟨952, 136, 6, 6, 64⟩,
  ⟨952, 144, 6, 6, 66⟩,
  ⟨952, 160, 6, 6, 66⟩,
  ⟨952, 168, 6, 6, 82⟩,
  ⟨952, 256, 6, 6, 40⟩,
  ⟨952, 264, 6, 6, 66⟩,
  ⟨952, 272, 6, 8, 66⟩,
  ⟨952, 288, 6, 6, 64⟩,
  ⟨952, 296, 6, 6, 80⟩,
  ⟨952, 512, 6, 6, 40⟩,
  ⟨952, 520, 6, 8, 66⟩,
  ⟨952, 528, 4, 8, 62⟩,
  ⟨952, 544, 6, 6, 66⟩,
  ⟨952, 552, 4, 8, 78⟩,
  ⟨952, 640, 6, 6, 66⟩,
  ⟨952, 648, 4, 8, 78⟩,
  ⟨952, 656, 4, 8, 74⟩,
  ⟨952, 672, 4, 8, 82⟩,
  ⟨952, 680, 4, 8, 86⟩,
  ⟨952, 768, 6, 8, 66⟩,
  ⟨952, 776, 4, 8, 78⟩,
  ⟨952, 784, 4, 8, 74⟩,
  ⟨952, 800, 4, 8, 78⟩,
  ⟨952, 808, 4, 8, 82⟩,
  ⟨953, 1, 6, 4, 42⟩,
  ⟨953, 8, 6, 4, 42⟩,
  ⟨953, 9, 4, 6, 64⟩,
  ⟨953, 16, 4, 6, 42⟩,
  ⟨953, 17, 4, 6, 64⟩,
  ⟨953, 32, 6, 4, 40⟩,
  ⟨953, 33, 4, 4, 66⟩,
  ⟨953, 40, 4, 4, 66⟩,
  ⟨953, 41, 4, 6, 78⟩,
  ⟨953, 128, 6, 4, 40⟩,
  ⟨953, 129, 4, 4, 66⟩,
  ⟨953, 136, 4, 4, 66⟩,
  ⟨953, 137, 4, 6, 78⟩,
  ⟨953, 144, 4, 6, 64⟩,
  ⟨953, 145, 4, 6, 80⟩,
  ⟨953, 160, 4, 4, 68⟩,
  ⟨953, 161, 4, 6, 82⟩,
  ⟨953, 168, 4, 6, 82⟩,
  ⟨953, 169, 4, 6, 90⟩,
  ⟨953, 256, 4, 6, 42⟩,
  ⟨953, 264, 4, 6, 64⟩,
  ⟨953, 272, 4, 6, 64⟩,
  ⟨953, 288, 4, 6, 64⟩,
  ⟨953, 296, 4, 6, 80⟩,
  ⟨953, 512, 4, 6, 42⟩,
  ⟨953, 513, 4, 6, 64⟩,
  ⟨953, 520, 4, 6, 64⟩,
  ⟨953, 521, 4, 6, 80⟩,
  ⟨953, 528, 4, 6, 64⟩,
  ⟨953, 529, 4, 8, 80⟩,
  ⟨953, 544, 4, 6, 64⟩,
  ⟨953, 545, 4, 6, 80⟩,
  ⟨953, 552, 4, 6, 80⟩,
  ⟨953, 553, 4, 8, 88⟩,
  ⟨953, 640, 4, 6, 64⟩,
  ⟨953, 641, 4, 6, 80⟩,
  ⟨953, 648, 4, 6, 80⟩,
  ⟨953, 649, 4, 8, 88⟩,
  ⟨953, 656, 4, 8, 80⟩,
  ⟨953, 657, 3, 8, 90⟩,
  ⟨953, 672, 4, 6, 82⟩,
  ⟨953, 673, 4, 8, 92⟩,
  ⟨953, 680, 4, 8, 92⟩,
  ⟨953, 681, 4, 8, 94⟩,
  ⟨953, 768, 4, 6, 64⟩,
  ⟨953, 776, 4, 8, 80⟩,
  ⟨953, 784, 3, 8, 78⟩,
  ⟨953, 800, 4, 8, 80⟩,
  ⟨953, 808, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range952Keys : erdos1011PriceS10A5L9Range952Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range952Domain 952 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range952Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range952Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range952 {R J : Nat}
    (hR : 952 ≤ R ∧ R < 954) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range952Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range952Keys erdos1011PriceS10A5L9Range952Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range952
