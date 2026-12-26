import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range969Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range969Table : List Erdos1011PriceWitness := [
  ⟨969, 1, 6, 6, 36⟩,
  ⟨969, 8, 6, 4, 36⟩,
  ⟨969, 9, 6, 6, 60⟩,
  ⟨969, 64, 6, 6, 36⟩,
  ⟨969, 65, 6, 6, 62⟩,
  ⟨969, 72, 6, 6, 60⟩,
  ⟨969, 73, 6, 6, 74⟩,
  ⟨969, 128, 6, 6, 36⟩,
  ⟨969, 129, 6, 6, 64⟩,
  ⟨969, 136, 6, 6, 62⟩,
  ⟨969, 137, 6, 8, 78⟩,
  ⟨969, 256, 6, 6, 36⟩,
  ⟨969, 264, 6, 6, 62⟩,
  ⟨969, 320, 6, 6, 64⟩,
  ⟨969, 328, 6, 8, 78⟩,
  ⟨969, 512, 6, 6, 36⟩,
  ⟨969, 513, 6, 6, 64⟩,
  ⟨969, 520, 6, 6, 62⟩,
  ⟨969, 521, 6, 8, 78⟩,
  ⟨969, 576, 6, 6, 64⟩,
  ⟨969, 577, 4, 8, 80⟩,
  ⟨969, 584, 6, 8, 78⟩,
  ⟨969, 585, 4, 8, 82⟩,
  ⟨969, 640, 6, 8, 64⟩,
  ⟨969, 641, 4, 8, 78⟩,
  ⟨969, 648, 4, 8, 78⟩,
  ⟨969, 649, 4, 8, 84⟩,
  ⟨969, 768, 6, 8, 64⟩,
  ⟨969, 776, 4, 8, 78⟩,
  ⟨969, 832, 4, 8, 78⟩,
  ⟨969, 840, 4, 8, 84⟩,
  ⟨970, 2, 6, 4, 44⟩,
  ⟨970, 8, 6, 4, 46⟩,
  ⟨970, 10, 6, 4, 70⟩,
  ⟨970, 64, 6, 6, 46⟩,
  ⟨970, 66, 6, 6, 70⟩,
  ⟨970, 72, 6, 6, 70⟩,
  ⟨970, 74, 6, 6, 82⟩,
  ⟨970, 128, 6, 8, 44⟩,
  ⟨970, 130, 6, 6, 70⟩,
  ⟨970, 136, 6, 8, 70⟩,
  ⟨970, 138, 6, 8, 84⟩,
  ⟨970, 256, 6, 6, 46⟩,
  ⟨970, 258, 6, 6, 70⟩,
  ⟨970, 264, 6, 6, 70⟩,
  ⟨970, 266, 6, 6, 84⟩,
  ⟨970, 320, 6, 6, 72⟩,
  ⟨970, 322, 6, 6, 86⟩,
  ⟨970, 328, 6, 6, 84⟩,
  ⟨970, 330, 6, 8, 88⟩,
  ⟨970, 512, 6, 8, 44⟩,
  ⟨970, 514, 6, 6, 70⟩,
  ⟨970, 520, 6, 8, 70⟩,
  ⟨970, 522, 6, 8, 84⟩,
  ⟨970, 576, 6, 8, 70⟩,
  ⟨970, 578, 6, 8, 84⟩,
  ⟨970, 584, 4, 8, 84⟩,
  ⟨970, 586, 6, 8, 86⟩,
  ⟨970, 640, 4, 8, 68⟩,
  ⟨970, 642, 4, 8, 80⟩,
  ⟨970, 648, 4, 8, 80⟩,
  ⟨970, 650, 4, 8, 86⟩,
  ⟨970, 768, 6, 8, 70⟩,
  ⟨970, 770, 6, 8, 84⟩,
  ⟨970, 776, 6, 8, 84⟩,
  ⟨970, 778, 6, 8, 88⟩,
  ⟨970, 832, 4, 8, 84⟩,
  ⟨970, 834, 4, 8, 90⟩,
  ⟨970, 840, 4, 8, 86⟩,
  ⟨970, 842, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range969Keys : erdos1011PriceS10A5L9Range969Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range969Domain 969 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range969Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range969Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range969 {R J : Nat}
    (hR : 969 ≤ R ∧ R < 971) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range969Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range969Keys erdos1011PriceS10A5L9Range969Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range969
