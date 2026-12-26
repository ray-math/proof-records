import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange928Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange928Table : List Erdos1011PriceWitness := [
  ⟨928, 32, 8, 6, 30⟩,
  ⟨928, 128, 8, 8, 32⟩,
  ⟨928, 160, 8, 8, 48⟩,
  ⟨928, 256, 8, 8, 32⟩,
  ⟨928, 288, 8, 8, 48⟩,
  ⟨928, 384, 6, 10, 52⟩,
  ⟨928, 416, 8, 10, 54⟩,
  ⟨928, 512, 8, 8, 32⟩,
  ⟨928, 544, 8, 8, 48⟩,
  ⟨928, 640, 6, 10, 52⟩,
  ⟨928, 672, 8, 10, 54⟩,
  ⟨928, 768, 6, 10, 52⟩,
  ⟨928, 800, 8, 10, 54⟩,
  ⟨928, 896, 4, 12, 54⟩,
  ⟨928, 928, 0, 12, 48⟩,
  ⟨929, 1, 8, 4, 38⟩,
  ⟨929, 32, 8, 4, 38⟩,
  ⟨929, 33, 8, 6, 60⟩,
  ⟨929, 128, 8, 8, 40⟩,
  ⟨929, 129, 6, 8, 64⟩,
  ⟨929, 160, 6, 8, 64⟩,
  ⟨929, 161, 6, 8, 72⟩,
  ⟨929, 256, 8, 8, 40⟩,
  ⟨929, 257, 6, 8, 64⟩,
  ⟨929, 288, 6, 8, 64⟩,
  ⟨929, 289, 6, 8, 72⟩,
  ⟨929, 384, 6, 10, 62⟩,
  ⟨929, 385, 6, 10, 72⟩,
  ⟨929, 416, 6, 10, 72⟩,
  ⟨929, 417, 6, 10, 70⟩,
  ⟨929, 512, 8, 8, 40⟩,
  ⟨929, 513, 6, 8, 64⟩,
  ⟨929, 544, 6, 8, 64⟩,
  ⟨929, 545, 6, 8, 72⟩,
  ⟨929, 640, 6, 10, 62⟩,
  ⟨929, 641, 6, 10, 72⟩,
  ⟨929, 672, 6, 10, 72⟩,
  ⟨929, 673, 6, 10, 70⟩,
  ⟨929, 768, 6, 10, 62⟩,
  ⟨929, 769, 6, 10, 72⟩,
  ⟨929, 800, 6, 10, 72⟩,
  ⟨929, 801, 6, 10, 70⟩,
  ⟨929, 896, 4, 10, 64⟩,
  ⟨929, 897, 2, 10, 66⟩,
  ⟨929, 928, 2, 10, 66⟩,
  ⟨929, 929, 0, 12, 60⟩,
  ⟨930, 2, 8, 6, 38⟩,
  ⟨930, 32, 8, 6, 38⟩,
  ⟨930, 34, 6, 6, 60⟩,
  ⟨930, 128, 6, 8, 40⟩,
  ⟨930, 130, 6, 8, 60⟩,
  ⟨930, 160, 6, 8, 60⟩,
  ⟨930, 162, 6, 8, 68⟩,
  ⟨930, 256, 6, 8, 40⟩,
  ⟨930, 258, 6, 8, 60⟩,
  ⟨930, 288, 6, 8, 60⟩,
  ⟨930, 290, 6, 8, 68⟩,
  ⟨930, 384, 6, 8, 60⟩,
  ⟨930, 386, 6, 10, 70⟩,
  ⟨930, 416, 6, 10, 70⟩,
  ⟨930, 418, 6, 10, 68⟩,
  ⟨930, 512, 6, 8, 40⟩,
  ⟨930, 514, 6, 8, 60⟩,
  ⟨930, 544, 6, 8, 60⟩,
  ⟨930, 546, 6, 8, 68⟩,
  ⟨930, 640, 6, 8, 60⟩,
  ⟨930, 642, 6, 10, 70⟩,
  ⟨930, 672, 6, 10, 70⟩,
  ⟨930, 674, 6, 10, 68⟩,
  ⟨930, 768, 6, 8, 60⟩,
  ⟨930, 770, 6, 10, 70⟩,
  ⟨930, 800, 6, 10, 70⟩,
  ⟨930, 802, 6, 10, 68⟩,
  ⟨930, 896, 4, 10, 66⟩,
  ⟨930, 898, 4, 10, 68⟩,
  ⟨930, 928, 4, 10, 68⟩,
  ⟨930, 930, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange928Keys : erdos1011PriceS10A6L7EdgeRange928Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange928Domain 928 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange928Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange928Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange928 {R J : Nat}
    (hR : 928 ≤ R ∧ R < 931) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange928Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange928Keys erdos1011PriceS10A6L7EdgeRange928Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange928
