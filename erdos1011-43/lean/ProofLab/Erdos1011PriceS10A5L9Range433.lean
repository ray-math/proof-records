import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range433Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 8, 8, 42⟩,
  ⟨433, 16, 8, 8, 42⟩,
  ⟨433, 17, 8, 8, 68⟩,
  ⟨433, 32, 8, 6, 42⟩,
  ⟨433, 33, 8, 8, 66⟩,
  ⟨433, 128, 8, 6, 42⟩,
  ⟨433, 129, 8, 8, 66⟩,
  ⟨433, 144, 8, 8, 66⟩,
  ⟨433, 145, 8, 8, 78⟩,
  ⟨433, 160, 8, 8, 68⟩,
  ⟨433, 161, 8, 8, 80⟩,
  ⟨433, 256, 8, 8, 42⟩,
  ⟨433, 272, 6, 10, 64⟩,
  ⟨433, 288, 6, 8, 66⟩,
  ⟨434, 2, 8, 6, 42⟩,
  ⟨434, 16, 8, 8, 42⟩,
  ⟨434, 18, 6, 8, 66⟩,
  ⟨434, 32, 8, 8, 42⟩,
  ⟨434, 34, 8, 8, 66⟩,
  ⟨434, 128, 8, 8, 42⟩,
  ⟨434, 130, 8, 8, 66⟩,
  ⟨434, 144, 6, 8, 66⟩,
  ⟨434, 146, 6, 8, 72⟩,
  ⟨434, 160, 8, 8, 70⟩,
  ⟨434, 162, 8, 8, 80⟩,
  ⟨434, 256, 8, 8, 42⟩,
  ⟨434, 258, 8, 8, 68⟩,
  ⟨434, 272, 6, 8, 66⟩,
  ⟨434, 274, 6, 10, 74⟩,
  ⟨434, 288, 8, 8, 66⟩,
  ⟨434, 290, 8, 8, 78⟩,
  ⟨435, 1, 6, 8, 46⟩,
  ⟨435, 2, 6, 6, 48⟩,
  ⟨435, 16, 6, 6, 48⟩,
  ⟨435, 17, 6, 8, 72⟩,
  ⟨435, 18, 6, 8, 72⟩,
  ⟨435, 32, 8, 6, 46⟩,
  ⟨435, 33, 6, 8, 72⟩,
  ⟨435, 34, 6, 6, 74⟩,
  ⟨435, 128, 8, 6, 46⟩,
  ⟨435, 129, 6, 8, 72⟩,
  ⟨435, 130, 6, 6, 74⟩,
  ⟨435, 144, 6, 6, 74⟩,
  ⟨435, 145, 6, 8, 88⟩,
  ⟨435, 146, 6, 8, 86⟩,
  ⟨435, 160, 6, 6, 76⟩,
  ⟨435, 161, 6, 8, 90⟩,
  ⟨435, 162, 6, 8, 90⟩,
  ⟨435, 256, 6, 8, 46⟩,
  ⟨435, 258, 6, 8, 72⟩,
  ⟨435, 272, 6, 8, 72⟩,
  ⟨435, 274, 6, 8, 88⟩,
  ⟨435, 288, 6, 8, 72⟩,
  ⟨435, 290, 6, 8, 88⟩,
  ⟨436, 4, 8, 6, 42⟩,
  ⟨436, 16, 8, 8, 42⟩,
  ⟨436, 20, 8, 8, 68⟩,
  ⟨436, 32, 8, 8, 42⟩,
  ⟨436, 36, 8, 8, 66⟩,
  ⟨436, 128, 8, 8, 42⟩,
  ⟨436, 132, 8, 8, 66⟩,
  ⟨436, 144, 8, 8, 66⟩,
  ⟨436, 148, 8, 8, 78⟩,
  ⟨436, 160, 8, 8, 70⟩,
  ⟨436, 164, 8, 8, 80⟩,
  ⟨436, 256, 8, 8, 42⟩,
  ⟨436, 260, 6, 8, 66⟩,
  ⟨436, 272, 6, 8, 66⟩,
  ⟨436, 276, 6, 10, 74⟩,
  ⟨436, 288, 6, 8, 66⟩,
  ⟨436, 292, 6, 8, 72⟩]

theorem erdos1011PriceS10A5L9Range433Keys : erdos1011PriceS10A5L9Range433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range433Domain 433 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range433Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range433Keys erdos1011PriceS10A5L9Range433Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range433
