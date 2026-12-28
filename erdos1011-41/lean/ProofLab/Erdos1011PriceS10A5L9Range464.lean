import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range464Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range464Table : List Erdos1011PriceWitness := [
  ⟨464, 16, 10, 6, 38⟩,
  ⟨464, 64, 10, 8, 38⟩,
  ⟨464, 80, 8, 8, 58⟩,
  ⟨464, 128, 8, 10, 36⟩,
  ⟨464, 144, 8, 10, 54⟩,
  ⟨464, 256, 8, 8, 40⟩,
  ⟨464, 272, 8, 8, 56⟩,
  ⟨464, 320, 8, 8, 58⟩,
  ⟨464, 336, 8, 10, 60⟩,
  ⟨465, 1, 8, 8, 44⟩,
  ⟨465, 16, 8, 6, 42⟩,
  ⟨465, 17, 8, 8, 68⟩,
  ⟨465, 64, 8, 6, 44⟩,
  ⟨465, 65, 8, 8, 68⟩,
  ⟨465, 80, 8, 8, 68⟩,
  ⟨465, 81, 8, 8, 78⟩,
  ⟨465, 128, 8, 8, 44⟩,
  ⟨465, 129, 8, 10, 70⟩,
  ⟨465, 144, 8, 8, 68⟩,
  ⟨465, 145, 8, 10, 80⟩,
  ⟨465, 256, 8, 8, 44⟩,
  ⟨465, 272, 8, 8, 68⟩,
  ⟨465, 320, 8, 8, 70⟩,
  ⟨465, 336, 8, 10, 80⟩,
  ⟨466, 2, 8, 6, 44⟩,
  ⟨466, 16, 8, 6, 44⟩,
  ⟨466, 18, 8, 6, 68⟩,
  ⟨466, 64, 8, 8, 44⟩,
  ⟨466, 66, 8, 8, 68⟩,
  ⟨466, 80, 8, 8, 70⟩,
  ⟨466, 82, 8, 8, 78⟩,
  ⟨466, 128, 8, 10, 42⟩,
  ⟨466, 130, 6, 10, 66⟩,
  ⟨466, 144, 6, 10, 66⟩,
  ⟨466, 146, 6, 10, 74⟩,
  ⟨466, 256, 8, 8, 44⟩,
  ⟨466, 258, 8, 8, 70⟩,
  ⟨466, 272, 8, 8, 68⟩,
  ⟨466, 274, 8, 8, 78⟩,
  ⟨466, 320, 8, 8, 68⟩,
  ⟨466, 322, 8, 8, 80⟩,
  ⟨466, 336, 8, 8, 80⟩,
  ⟨466, 338, 8, 10, 76⟩,
  ⟨467, 1, 6, 8, 48⟩,
  ⟨467, 2, 8, 6, 48⟩,
  ⟨467, 16, 8, 4, 46⟩,
  ⟨467, 17, 6, 8, 74⟩,
  ⟨467, 18, 6, 6, 74⟩,
  ⟨467, 64, 8, 6, 46⟩,
  ⟨467, 65, 6, 8, 74⟩,
  ⟨467, 66, 6, 6, 76⟩,
  ⟨467, 80, 6, 6, 76⟩,
  ⟨467, 81, 6, 8, 90⟩,
  ⟨467, 82, 6, 8, 90⟩,
  ⟨467, 128, 6, 8, 48⟩,
  ⟨467, 129, 6, 8, 74⟩,
  ⟨467, 130, 6, 8, 74⟩,
  ⟨467, 144, 6, 8, 74⟩,
  ⟨467, 145, 6, 8, 90⟩,
  ⟨467, 146, 6, 8, 88⟩,
  ⟨467, 256, 6, 8, 48⟩,
  ⟨467, 258, 6, 8, 74⟩,
  ⟨467, 272, 6, 8, 74⟩,
  ⟨467, 274, 6, 8, 88⟩,
  ⟨467, 320, 6, 8, 74⟩,
  ⟨467, 322, 6, 8, 90⟩,
  ⟨467, 336, 6, 8, 90⟩,
  ⟨467, 338, 6, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range464Keys : erdos1011PriceS10A5L9Range464Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range464Domain 464 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range464Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range464Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range464 {R J : Nat}
    (hR : 464 ≤ R ∧ R < 468) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range464Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range464Keys erdos1011PriceS10A5L9Range464Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range464
