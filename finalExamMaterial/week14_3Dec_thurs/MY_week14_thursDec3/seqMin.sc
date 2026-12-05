// #Sireum #Logika

//∀ ∃

import org.sireum._

//return the smallest element in list
def min(list: ZS): Z = {
    //contract?
    Contract(
        Requires(list.size > 0), 
        //no modifies, list isn't changing
        Ensures(
            //what I am returning is less than or equal to all elements
            All(0 until list.size) (k => (Res[Z] <= list(k))),
            //what I am returniong IS an element in the sequence
            Exists(0 until list.size) (k => (Res[Z] == list(k)))
        )
    )

    var small: Z = list(0)
    var i: Z = 1
    
    while (i < list.size) {
        //invariant?
        Invariant(
            Modifies(i, small), 
            //bound the loop counter
            i >= 1, 
            i <= list.size, 
            //don't need to say size doesn't change bc sequence isn't modified
            All(0 until i) (k => (small <= list(k))),
            Exists(0 until i) (k => (small == list(k)))
        )

        if (list(i) < small) {
            small = list(i)
        }
        i = i + 1
    }

    return small
}

////////////// Calling code ///////////////////

var test: ZS = ZS(8,1,0,10,9,2,0)
var testMin: Z = min(test)

//what should testMin be?
assert(testMin == 0)