import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range471Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range471Table : List Erdos1011PriceWitness := [
  ⟨471, 1, 6, 6, 50⟩,
  ⟨471, 2, 6, 6, 50⟩,
  ⟨471, 4, 6, 4, 50⟩,
  ⟨471, 5, 6, 6, 82⟩,
  ⟨471, 16, 6, 2, 48⟩,
  ⟨471, 17, 6, 6, 80⟩,
  ⟨471, 18, 6, 6, 80⟩,
  ⟨471, 20, 6, 4, 80⟩,
  ⟨471, 21, 6, 6, 102⟩,
  ⟨471, 64, 6, 4, 50⟩,
  ⟨471, 65, 6, 6, 82⟩,
  ⟨471, 66, 6, 6, 82⟩,
  ⟨471, 68, 6, 6, 80⟩,
  ⟨471, 69, 5, 8, 102⟩,
  ⟨471, 80, 6, 4, 80⟩,
  ⟨471, 81, 6, 6, 102⟩,
  ⟨471, 82, 6, 6, 102⟩,
  ⟨471, 84, 6, 6, 100⟩,
  ⟨471, 85, 5, 8, 112⟩,
  ⟨471, 128, 6, 6, 50⟩,
  ⟨471, 129, 5, 8, 82⟩,
  ⟨471, 130, 4, 8, 82⟩,
  ⟨471, 132, 6, 6, 82⟩,
  ⟨471, 133, 4, 8, 100⟩,
  ⟨471, 144, 6, 6, 80⟩,
  ⟨471, 145, 4, 8, 100⟩,
  ⟨471, 146, 4, 8, 98⟩,
  ⟨471, 148, 6, 6, 102⟩,
  ⟨471, 149, 4, 8, 110⟩,
  ⟨471, 256, 6, 6, 50⟩,
  ⟨471, 258, 5, 8, 82⟩,
  ⟨471, 260, 6, 6, 82⟩,
  ⟨471, 272, 6, 6, 80⟩,
  ⟨471, 274, 4, 8, 100⟩,
  ⟨471, 276, 6, 6, 102⟩,
  ⟨471, 320, 6, 6, 82⟩,
  ⟨471, 322, 4, 8, 100⟩,
  ⟨471, 324, 5, 8, 102⟩,
  ⟨471, 336, 6, 6, 102⟩,
  ⟨471, 338, 4, 8, 110⟩,
  ⟨471, 340, 5, 8, 112⟩,
  ⟨472, 8, 8, 8, 42⟩,
  ⟨472, 16, 8, 6, 42⟩,
  ⟨472, 64, 8, 6, 42⟩,
  ⟨472, 72, 8, 8, 66⟩,
  ⟨472, 80, 8, 8, 68⟩,
  ⟨472, 128, 8, 8, 42⟩,
  ⟨472, 136, 6, 10, 64⟩,
  ⟨472, 144, 6, 8, 66⟩,
  ⟨472, 256, 8, 8, 42⟩,
  ⟨472, 264, 8, 8, 68⟩,
  ⟨472, 272, 8, 8, 66⟩,
  ⟨472, 320, 8, 8, 66⟩,
  ⟨472, 328, 8, 8, 78⟩,
  ⟨472, 336, 8, 8, 80⟩,
  ⟨473, 1, 6, 6, 48⟩,
  ⟨473, 8, 6, 6, 48⟩,
  ⟨473, 9, 6, 8, 72⟩,
  ⟨473, 16, 8, 6, 46⟩,
  ⟨473, 17, 6, 6, 74⟩,
  ⟨473, 64, 8, 6, 46⟩,
  ⟨473, 65, 6, 6, 74⟩,
  ⟨473, 72, 6, 6, 74⟩,
  ⟨473, 73, 6, 8, 86⟩,
  ⟨473, 80, 6, 6, 76⟩,
  ⟨473, 81, 6, 8, 90⟩,
  ⟨473, 128, 6, 8, 46⟩,
  ⟨473, 129, 6, 8, 72⟩,
  ⟨473, 136, 6, 8, 72⟩,
  ⟨473, 137, 6, 8, 88⟩,
  ⟨473, 144, 6, 8, 72⟩,
  ⟨473, 145, 6, 8, 88⟩,
  ⟨473, 256, 6, 8, 46⟩,
  ⟨473, 264, 6, 8, 72⟩,
  ⟨473, 272, 6, 8, 72⟩,
  ⟨473, 320, 6, 8, 72⟩,
  ⟨473, 328, 6, 8, 88⟩,
  ⟨473, 336, 6, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range471Keys : erdos1011PriceS10A5L9Range471Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range471Domain 471 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range471Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range471Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range471 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 474) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range471Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range471Keys erdos1011PriceS10A5L9Range471Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range471
