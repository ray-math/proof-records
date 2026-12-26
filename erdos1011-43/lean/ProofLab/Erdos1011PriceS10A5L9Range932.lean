import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range932Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range932Table : List Erdos1011PriceWitness := [
  ⟨932, 4, 8, 6, 40⟩,
  ⟨932, 32, 8, 6, 38⟩,
  ⟨932, 36, 6, 6, 62⟩,
  ⟨932, 128, 8, 6, 38⟩,
  ⟨932, 132, 6, 6, 64⟩,
  ⟨932, 160, 8, 6, 64⟩,
  ⟨932, 164, 6, 8, 72⟩,
  ⟨932, 256, 8, 8, 40⟩,
  ⟨932, 260, 6, 8, 60⟩,
  ⟨932, 288, 6, 8, 62⟩,
  ⟨932, 292, 6, 8, 68⟩,
  ⟨932, 512, 6, 8, 38⟩,
  ⟨932, 516, 6, 8, 58⟩,
  ⟨932, 544, 6, 8, 58⟩,
  ⟨932, 548, 6, 8, 66⟩,
  ⟨932, 640, 6, 8, 58⟩,
  ⟨932, 644, 6, 8, 68⟩,
  ⟨932, 672, 6, 8, 70⟩,
  ⟨932, 676, 6, 10, 68⟩,
  ⟨932, 768, 6, 8, 58⟩,
  ⟨932, 772, 4, 10, 66⟩,
  ⟨932, 800, 6, 8, 68⟩,
  ⟨932, 804, 4, 10, 64⟩,
  ⟨933, 1, 6, 6, 44⟩,
  ⟨933, 4, 6, 4, 44⟩,
  ⟨933, 5, 6, 6, 70⟩,
  ⟨933, 32, 6, 4, 44⟩,
  ⟨933, 33, 6, 6, 68⟩,
  ⟨933, 36, 6, 4, 68⟩,
  ⟨933, 37, 6, 6, 82⟩,
  ⟨933, 128, 6, 6, 44⟩,
  ⟨933, 129, 6, 6, 68⟩,
  ⟨933, 132, 6, 6, 68⟩,
  ⟨933, 133, 6, 6, 84⟩,
  ⟨933, 160, 6, 6, 70⟩,
  ⟨933, 161, 6, 6, 84⟩,
  ⟨933, 164, 6, 6, 82⟩,
  ⟨933, 165, 6, 8, 88⟩,
  ⟨933, 256, 6, 8, 42⟩,
  ⟨933, 260, 6, 8, 68⟩,
  ⟨933, 288, 6, 8, 68⟩,
  ⟨933, 292, 6, 8, 82⟩,
  ⟨933, 512, 6, 8, 42⟩,
  ⟨933, 513, 6, 8, 68⟩,
  ⟨933, 516, 6, 8, 68⟩,
  ⟨933, 517, 6, 8, 84⟩,
  ⟨933, 544, 6, 8, 68⟩,
  ⟨933, 545, 6, 8, 82⟩,
  ⟨933, 548, 6, 8, 82⟩,
  ⟨933, 549, 6, 8, 86⟩,
  ⟨933, 640, 6, 8, 68⟩,
  ⟨933, 641, 4, 8, 82⟩,
  ⟨933, 644, 6, 8, 82⟩,
  ⟨933, 645, 4, 8, 88⟩,
  ⟨933, 672, 6, 8, 84⟩,
  ⟨933, 673, 4, 8, 88⟩,
  ⟨933, 676, 6, 8, 86⟩,
  ⟨933, 677, 6, 8, 84⟩,
  ⟨933, 768, 4, 8, 64⟩,
  ⟨933, 772, 4, 8, 76⟩,
  ⟨933, 800, 4, 8, 76⟩,
  ⟨933, 804, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range932Keys : erdos1011PriceS10A5L9Range932Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range932Domain 932 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range932Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range932Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range932 {R J : Nat}
    (hR : 932 ≤ R ∧ R < 934) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range932Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range932Keys erdos1011PriceS10A5L9Range932Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range932
