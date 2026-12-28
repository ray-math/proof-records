import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range944Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range944Table : List Erdos1011PriceWitness := [
  ⟨944, 16, 6, 6, 40⟩,
  ⟨944, 32, 8, 6, 38⟩,
  ⟨944, 128, 8, 6, 38⟩,
  ⟨944, 144, 6, 6, 60⟩,
  ⟨944, 160, 6, 8, 62⟩,
  ⟨944, 256, 6, 6, 40⟩,
  ⟨944, 272, 6, 8, 58⟩,
  ⟨944, 288, 6, 6, 60⟩,
  ⟨944, 512, 6, 8, 36⟩,
  ⟨944, 528, 6, 8, 56⟩,
  ⟨944, 544, 6, 8, 56⟩,
  ⟨944, 640, 6, 8, 56⟩,
  ⟨944, 656, 6, 8, 66⟩,
  ⟨944, 672, 6, 8, 70⟩,
  ⟨944, 768, 6, 8, 56⟩,
  ⟨944, 784, 4, 10, 66⟩,
  ⟨944, 800, 6, 8, 66⟩,
  ⟨945, 1, 6, 6, 40⟩,
  ⟨945, 16, 6, 6, 40⟩,
  ⟨945, 17, 6, 6, 66⟩,
  ⟨945, 32, 6, 4, 40⟩,
  ⟨945, 33, 6, 6, 64⟩,
  ⟨945, 128, 6, 4, 40⟩,
  ⟨945, 129, 6, 6, 64⟩,
  ⟨945, 144, 6, 6, 64⟩,
  ⟨945, 145, 6, 6, 80⟩,
  ⟨945, 160, 6, 6, 66⟩,
  ⟨945, 161, 6, 6, 82⟩,
  ⟨945, 256, 6, 6, 40⟩,
  ⟨945, 272, 6, 8, 66⟩,
  ⟨945, 288, 6, 6, 66⟩,
  ⟨945, 512, 6, 6, 40⟩,
  ⟨945, 513, 6, 8, 66⟩,
  ⟨945, 528, 6, 8, 66⟩,
  ⟨945, 529, 4, 8, 78⟩,
  ⟨945, 544, 6, 6, 66⟩,
  ⟨945, 545, 4, 8, 78⟩,
  ⟨945, 640, 6, 6, 66⟩,
  ⟨945, 641, 4, 8, 78⟩,
  ⟨945, 656, 4, 8, 78⟩,
  ⟨945, 657, 4, 8, 82⟩,
  ⟨945, 672, 4, 8, 82⟩,
  ⟨945, 673, 4, 8, 86⟩,
  ⟨945, 768, 4, 8, 62⟩,
  ⟨945, 784, 4, 8, 74⟩,
  ⟨945, 800, 4, 8, 74⟩]

theorem erdos1011PriceS10A5L9Range944Keys : erdos1011PriceS10A5L9Range944Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range944Domain 944 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range944Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range944Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range944 {R J : Nat}
    (hR : 944 ≤ R ∧ R < 946) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range944Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range944Keys erdos1011PriceS10A5L9Range944Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range944
